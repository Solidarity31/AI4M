import Mathlib.Data.List.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Init.Data.Nat.Bitwise.Lemmas
import Lean.Elab.Tactic.Omega


namespace Grid7

abbrev Point := Int × Int × Int
abbrev InGrid (p : Point) : Prop :=
  0 ≤ p.1 ∧ p.1 ≤ 6 ∧ 0 ≤ p.2.1 ∧ p.2.1 ≤ 6 ∧ 0 ≤ p.2.2 ∧ p.2.2 ≤ 6

def minor (x y u v r s : Int) : Int := (u-x)*(s-y) - (v-y)*(r-x)
abbrev Collinear (a b c : Point) : Prop :=
  minor a.1 a.2.1 b.1 b.2.1 c.1 c.2.1 = 0 ∧
  minor a.1 a.2.2 b.1 b.2.2 c.1 c.2.2 = 0 ∧
  minor a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2 = 0

def triples : List Point → Prop
  | [] => True
  | p :: ps => ps.Pairwise (fun q r => ¬Collinear p q r) ∧ triples ps

def pairB (f : α → α → Bool) : List α → Bool
  | [] => true
  | a :: as => as.all (f a) && pairB f as

theorem pairB_spec (f : α → α → Bool) (xs : List α) :
    pairB f xs = true ↔ xs.Pairwise (fun a b => f a b = true) := by
  induction xs with
  | nil => simp [pairB]
  | cons a xs ih => simp [pairB, List.pairwise_cons, ih]

def triplesB : List Point → Bool
  | [] => true
  | a :: xs => pairB (fun b c => decide (¬Collinear a b c)) xs && triplesB xs

theorem triplesB_spec (xs : List Point) : triplesB xs = true ↔ triples xs := by
  induction xs with
  | nil => simp [triplesB, triples]
  | cons a xs ih => simp only [triplesB, triples, Bool.and_eq_true, pairB_spec, decide_eq_true_eq, ih]

def Valid (xs : List Point) : Prop :=
  xs.Nodup ∧ (∀ p ∈ xs, InGrid p) ∧ triples xs

def check (xs : List Point) : Bool :=
  pairB (fun a b => decide (a ≠ b)) xs && xs.all (fun p => decide (InGrid p)) && triplesB xs

theorem check_spec (xs : List Point) : check xs = true ↔ Valid xs := by
  simp [check, Valid, List.Nodup, pairB_spec, triplesB_spec, and_assoc]

theorem minor_front (x y u v r s : Int) : minor u v x y r s = -minor x y u v r s := by
  unfold minor; ring

theorem minor_back (x y u v r s : Int) : minor x y r s u v = -minor x y u v r s := by
  unfold minor; ring

theorem col_front (a b c : Point) : Collinear b a c ↔ Collinear a b c := by
  unfold Collinear
  rw [minor_front a.1 a.2.1 b.1 b.2.1 c.1 c.2.1, minor_front a.1 a.2.2 b.1 b.2.2 c.1 c.2.2,
      minor_front a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2]; simp

theorem col_back (a b c : Point) : Collinear a c b ↔ Collinear a b c := by
  unfold Collinear
  rw [minor_back a.1 a.2.1 b.1 b.2.1 c.1 c.2.1, minor_back a.1 a.2.2 b.1 b.2.2 c.1 c.2.2,
      minor_back a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2]; simp

private theorem pair_members {R : α → α → Prop} (symm : ∀ a b, R a b → R b a)
    {xs : List α} (h : xs.Pairwise R) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs) (ne : a ≠ b) : R a b := by
  induction xs with
  | nil => simp at ha
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with eq | ma
    · subst a
      rcases List.mem_cons.mp hb with eq | mb
      · exact (ne eq.symm).elim
      · exact head b mb
    · rcases List.mem_cons.mp hb with eq | mb
      · subst b; exact symm p a (head a ma)
      · exact ih tail ma mb

theorem all_distinct_triples {xs : List Point} (h : triples xs) {a b c : Point}
    (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬Collinear a b c := by
  induction xs with
  | nil => simp at ha
  | cons p ps ih =>
    obtain ⟨head, tail⟩ := h
    have hp {u v : Point} (hu : u ∈ ps) (hv : v ∈ ps) (d : u ≠ v) : ¬Collinear p u v :=
      pair_members (fun q r n k => n ((col_back p q r).mp k)) head hu hv d
    rcases List.mem_cons.mp ha with ea | ma
    · subst a; exact hp ((List.mem_cons.mp hb).resolve_left ab.symm) ((List.mem_cons.mp hc).resolve_left ac.symm) bc
    · rcases List.mem_cons.mp hb with eb | mb
      · subst b; intro bad; exact hp ma ((List.mem_cons.mp hc).resolve_left bc.symm) ac ((col_front p a c).mp bad)
      · rcases List.mem_cons.mp hc with ec | mc
        · subst c; intro bad; exact hp ma mb ab ((col_front p a b).mp ((col_back a p b).mp bad))
        · exact ih tail ma mb mc

inductive AxisOrder | xyz | xzy | yxz | yzx | zxy | zyx deriving DecidableEq
abbrev Flips := Bool × Bool × Bool

def move (s : AxisOrder) (f : Flips) (p : Point) : Point :=
  let q : Point := match s with
    | .xyz => p | .xzy => (p.1,p.2.2,p.2.1) | .yxz => (p.2.1,p.1,p.2.2)
    | .yzx => (p.2.1,p.2.2,p.1) | .zxy => (p.2.2,p.1,p.2.1) | .zyx => (p.2.2,p.2.1,p.1)
  (if f.1 then 6-q.1 else q.1, if f.2.1 then 6-q.2.1 else q.2.1, if f.2.2 then 6-q.2.2 else q.2.2)

def Isometric (a b : List Point) : Prop := ∃ s f, (a.map (move s f)).Perm b

def orders : List AxisOrder := [.xyz,.xzy,.yxz,.yzx,.zxy,.zyx]
def signs : List Flips := [(false,false,false),(false,false,true),(false,true,false),(false,true,true),
   (true,false,false),(true,false,true),(true,true,false),(true,true,true)]

def word : List Point → Nat
  | [] => 0
  | p :: ps => 2^(49*p.1.toNat+7*p.2.1.toNat+p.2.2.toNat) + word ps

theorem word_perm {a b : List Point} (h : a.Perm b) : word a = word b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [word, ih]
  | swap _ _ _ => simp [word, Nat.add_left_comm]
  | trans _ _ ih jh => exact ih.trans jh

def orbitWords (xs : List Point) : List Nat := orders.flatMap (fun s => signs.map (fun f => word (xs.map (move s f))))

theorem separated {a b : List Point} (h : word b ∉ orbitWords a) : ¬Isometric a b := by
  rintro ⟨s,f,k⟩
  apply h
  rw [← word_perm k]
  apply List.mem_flatMap.mpr
  refine ⟨s, ?_, List.mem_map.mpr ⟨f, ?_, rfl⟩⟩
  · cases s <;> decide
  · rcases f with ⟨a,b,c⟩; cases a <;> cases b <;> cases c <;> decide

def GlobalUpper (n : Nat) : Prop := ∀ xs : List Point, Valid xs → xs.length ≤ n

example : check [(0,0,0),(3,3,3),(6,6,6)] = false := by decide
example : check [(0,0,0),(0,0,0)] = false := by decide
example : check [(7,0,0)] = false := by decide
example : check [(0,0,0),(0,6,0),(6,0,0)] = true := by decide
#print axioms check_spec
#print axioms all_distinct_triples
#print axioms separated
end Grid7


namespace Grid7.PaddingGeom

def idx (p : Point) : Nat := (p.1 + 16*p.2.1 + 256*p.2.2).toNat

def deltas : List Int := (List.range 13).map (fun i : Nat => (i : Int)-6)

def addOffset (k h : Nat) (dx dy : Int) : List (Nat × Nat) :=
  let t : Int := k
  let s : Int := h
  if (s*dx)%t = 0 ∧ (s*dy)%t = 0 then
    [(((s*dx)/t + 16*((s*dy)/t) + 256*s).toNat, (dx + 16*dy + 256*t).toNat)]
  else []

def offsets : List (Nat × Nat) :=
  (List.range 7).flatMap (fun k => ((List.range k).filter (fun h => decide (0<h))).flatMap
    (fun h => deltas.flatMap (fun dx => deltas.flatMap (fun dy => addOffset k h dx dy))))

private theorem delta_mem {x : Int} (lo : -6 ≤ x) (hi : x ≤ 6) : x ∈ deltas := by
  apply List.mem_map.mpr
  refine ⟨(x+6).toNat,List.mem_range.mpr (by omega),?_⟩
  omega

theorem z_offsets {a b c : Point} (ha : InGrid a) (hb : InGrid b) (hc : InGrid c)
    (hab : a.2.2 < b.2.2) (hbc : b.2.2 < c.2.2) (col : Collinear a b c) :
    (idx b-idx a,idx c-idx a) ∈ offsets ∧ idx a ≤ idx b ∧ idx a ≤ idx c := by
  rcases ha with ⟨ax,ax',ay,ay',az,az'⟩
  rcases hb with ⟨bx,bx',by0,by',bz,bz'⟩
  rcases hc with ⟨cx,cx',cy,cy',cz,cz'⟩
  let k := c.2.2-a.2.2
  let h := b.2.2-a.2.2
  let dx := c.1-a.1
  let dy := c.2.1-a.2.1
  have hk : 0 < k := by dsimp [k]; omega
  have hh : 0 < h := by dsimp [h]; omega
  have ex : h*dx = k*(b.1-a.1) := by
    have t := col.2.1
    unfold minor at t
    dsimp [h,dx,k]; nlinarith only [t]
  have ey : h*dy = k*(b.2.1-a.2.1) := by
    have t := col.2.2
    unfold minor at t
    dsimp [h,dy,k]; nlinarith only [t]
  refine ⟨?_,by unfold idx; omega,by unfold idx; omega⟩
  apply List.mem_flatMap.mpr
  refine ⟨k.toNat,List.mem_range.mpr (by dsimp [k]; omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨h.toNat,List.mem_filter.mpr ⟨List.mem_range.mpr (by dsimp [k,h]; omega),
    decide_eq_true (by omega)⟩,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨dx,delta_mem (by dsimp [dx]; omega) (by dsimp [dx]; omega),?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨dy,delta_mem (by dsimp [dy]; omega) (by dsimp [dy]; omega),?_⟩
  simp only [addOffset,Int.toNat_of_nonneg (le_of_lt hk),Int.toNat_of_nonneg (le_of_lt hh),
    ex,ey,Int.mul_emod_right,eq_self,true_and,if_true,Int.mul_ediv_cancel_left _ (ne_of_gt hk),
    List.mem_singleton]
  apply Prod.ext <;> dsimp [idx,dx,dy,k,h] <;> omega

def swapY (p : Point) : Point := (p.1,p.2.2,p.2.1)
def swapX (p : Point) : Point := (p.2.2,p.2.1,p.1)

def ZSafe (xs : List Point) : Prop := ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs,
  a.2.2 < b.2.2 → b.2.2 < c.2.2 → ¬Collinear a b c

private theorem z_tie {a b c : Point} (col : Collinear a b c) (ab : a ≠ b)
    (same : a.2.2 = b.2.2) : a.2.2 = c.2.2 := by
  by_contra ne
  have diff : c.2.2-a.2.2 ≠ 0 := by omega
  have x := col.2.1
  have y := col.2.2
  simp only [minor,←same,sub_self,zero_mul,sub_zero] at x y
  have ix := (mul_eq_zero.mp x).resolve_right diff
  have iy := (mul_eq_zero.mp y).resolve_right diff
  apply ab
  apply Prod.ext
  · omega
  · apply Prod.ext
    · omega
    · exact same

private theorem z_constant {xs : List Point} (safe : ZSafe xs) {a b c : Point}
    (ma : a ∈ xs) (mb : b ∈ xs) (mc : c ∈ xs)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (col : Collinear a b c) :
    a.2.2 = b.2.2 := by
  by_cases e : a.2.2 = b.2.2
  · exact e
  by_cases f : a.2.2 = c.2.2
  · exact z_tie ((col_back a b c).mpr col) ac f
  by_cases g : b.2.2 = c.2.2
  · have cc := (col_back b a c).mpr ((col_front a b c).mpr col)
    exact (z_tie cc bc g).symm
  exfalso
  have p := (col_front a b c).mpr col
  have q := (col_back a b c).mpr col
  have r := (col_back b a c).mpr p
  have s := (col_front a c b).mpr q
  have t := (col_front b c a).mpr r
  by_cases v : a.2.2 < b.2.2
  · by_cases w : b.2.2 < c.2.2
    · exact safe a ma b mb c mc v w col
    · by_cases u : a.2.2 < c.2.2
      · exact safe a ma c mc b mb u (by omega) q
      · exact safe c mc a ma b mb (by omega) v s
  · by_cases w : a.2.2 < c.2.2
    · exact safe b mb a ma c mc (by omega) w p
    · by_cases u : b.2.2 < c.2.2
      · exact safe b mb c mc a ma u (by omega) r
      · exact safe c mc b mb a ma (by omega) (by omega) t

private theorem minor_rev (x y u v r s : Int) : minor y x v u s r = -minor x y u v r s := by
  unfold minor; ring

private theorem colY {a b c : Point} (h : Collinear a b c) : Collinear (swapY a) (swapY b) (swapY c) := by
  refine ⟨h.2.1,h.1,?_⟩
  change minor a.2.2 a.2.1 b.2.2 b.2.1 c.2.2 c.2.1 = 0
  rw [minor_rev a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2,h.2.2] <;> decide

private theorem colX {a b c : Point} (h : Collinear a b c) : Collinear (swapX a) (swapX b) (swapX c) := by
  change minor a.2.2 a.2.1 b.2.2 b.2.1 c.2.2 c.2.1 = 0 ∧
    minor a.2.2 a.1 b.2.2 b.1 c.2.2 c.1 = 0 ∧ minor a.2.1 a.1 b.2.1 b.1 c.2.1 c.1 = 0
  rw [minor_rev a.2.1 a.2.2 b.2.1 b.2.2 c.2.1 c.2.2,
    minor_rev a.1 a.2.2 b.1 b.2.2 c.1 c.2.2,minor_rev a.1 a.2.1 b.1 b.2.1 c.1 c.2.1,
    h.2.2,h.2.1,h.1] <;> decide

theorem all_axes (xs : List Point) (hz : ZSafe xs) (hy : ZSafe (xs.map swapY))
    (hx : ZSafe (xs.map swapX)) : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs,
    a ≠ b → a ≠ c → b ≠ c → ¬ Collinear a b c := by
  intro a ma b mb c mc ab ac bc col
  have iy : Function.Injective swapY := by
    intro p q pq
    exact congrArg swapY pq
  have ix : Function.Injective swapX := by
    intro p q pq
    exact congrArg swapX pq
  have z := z_constant hz ma mb mc ab ac bc col
  have y := z_constant hy (List.mem_map_of_mem ma) (List.mem_map_of_mem mb) (List.mem_map_of_mem mc)
    (fun h => ab (iy h)) (fun h => ac (iy h)) (fun h => bc (iy h)) (colY col)
  have x := z_constant hx (List.mem_map_of_mem ma) (List.mem_map_of_mem mb) (List.mem_map_of_mem mc)
    (fun h => ab (ix h)) (fun h => ac (ix h)) (fun h => bc (ix h)) (colX col)
  exact ab (Prod.ext x (Prod.ext y z))

#print axioms z_offsets
#print axioms all_axes
end Grid7.PaddingGeom


namespace Grid7.BoardBits

def clear (w : Nat) (step : Nat × Nat) : Bool :=
  (w &&& (w >>> step.1) &&& (w >>> step.2)) == 0

theorem absent {w i j k : Nat} (hi : w.testBit i = true)
    (hj : w.testBit j = true) (hk : w.testBit k = true)
    (ij : i ≤ j) (ik : i ≤ k) : clear w (j-i,k-i) ≠ true := by
  intro hc
  have h : w &&& (w >>> (j-i)) &&& (w >>> (k-i)) = 0 := by simpa [clear] using hc
  have e := congrArg (fun x : Nat => x.testBit i) h
  have ej : j-i+i=j := by omega
  have ek : k-i+i=k := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, ej, ek, hi, hj, hk, Nat.zero_testBit] at e
  contradiction

private theorem pair_from (ps : List Point) (r : Point → Point → Prop) (d : ps.Nodup)
    (h : ∀ a ∈ ps, ∀ b ∈ ps, a ≠ b → r a b) : ps.Pairwise r := by
  induction ps with
  | nil => simp
  | cons a ps ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp d
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb
      apply h a (by simp) b (List.mem_cons_of_mem a hb)
      intro eq
      exact fresh (eq ▸ hb)
    · exact ih tail (fun p hp q hq => h p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq))

theorem triples_from (xs : List Point) (d : xs.Nodup)
    (h : ∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → a ≠ c → b ≠ c → ¬ Collinear a b c) :
    triples xs := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp d
    constructor
    · apply pair_from xs _ tail
      intro b hb c hc bc
      apply h a (by simp) b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) _ _ bc
      · intro eq; exact fresh (eq ▸ hb)
      · intro eq; exact fresh (eq ▸ hc)
    · apply ih tail
      intro p hp q hq r hr
      exact h p (List.mem_cons_of_mem a hp) q (List.mem_cons_of_mem a hq) r (List.mem_cons_of_mem a hr)
#print axioms absent
#print axioms triples_from
end Grid7.BoardBits

namespace Grid7.BoardBits
set_option maxRecDepth 200000
set_option maxHeartbeats 0
def table : List (Nat × Nat) := [(205, 410), (221, 442), (237, 474), (253, 506), (269, 538), (285, 570), (301, 602), (206, 412), (222, 444), (238, 476), (254, 508), (270, 540), (286, 572), (302, 604), (207, 414), (223, 446), (239, 478), (255, 510), (271, 542), (287, 574), (303, 606), (208, 416), (224, 448), (240, 480), (256, 512), (272, 544), (288, 576), (304, 608), (209, 418), (225, 450), (241, 482), (257, 514), (273, 546), (289, 578), (305, 610), (210, 420), (226, 452), (242, 484), (258, 516), (274, 548), (290, 580), (306, 612), (211, 422), (227, 454), (243, 486), (259, 518), (275, 550), (291, 582), (307, 614), (222, 666), (238, 714), (254, 762), (270, 810), (286, 858), (223, 669), (239, 717), (255, 765), (271, 813), (287, 861), (224, 672), (240, 720), (256, 768), (272, 816), (288, 864), (225, 675), (241, 723), (257, 771), (273, 819), (289, 867), (226, 678), (242, 726), (258, 774), (274, 822), (290, 870), (444, 666), (476, 714), (508, 762), (540, 810), (572, 858), (446, 669), (478, 717), (510, 765), (542, 813), (574, 861), (448, 672), (480, 720), (512, 768), (544, 816), (576, 864), (450, 675), (482, 723), (514, 771), (546, 819), (578, 867), (452, 678), (484, 726), (516, 774), (548, 822), (580, 870), (239, 956), (255, 1020), (271, 1084), (240, 960), (256, 1024), (272, 1088), (241, 964), (257, 1028), (273, 1092), (461, 922), (477, 954), (493, 986), (509, 1018), (525, 1050), (541, 1082), (557, 1114), (462, 924), (478, 956), (494, 988), (510, 1020), (526, 1052), (542, 1084), (558, 1116), (463, 926), (479, 958), (495, 990), (511, 1022), (527, 1054), (543, 1086), (559, 1118), (464, 928), (480, 960), (496, 992), (512, 1024), (528, 1056), (544, 1088), (560, 1120), (465, 930), (481, 962), (497, 994), (513, 1026), (529, 1058), (545, 1090), (561, 1122), (466, 932), (482, 964), (498, 996), (514, 1028), (530, 1060), (546, 1092), (562, 1124), (467, 934), (483, 966), (499, 998), (515, 1030), (531, 1062), (547, 1094), (563, 1126), (717, 956), (765, 1020), (813, 1084), (720, 960), (768, 1024), (816, 1088), (723, 964), (771, 1028), (819, 1092), (239, 1195), (255, 1275), (271, 1355), (240, 1200), (256, 1280), (272, 1360), (241, 1205), (257, 1285), (273, 1365), (478, 1195), (510, 1275), (542, 1355), (480, 1200), (512, 1280), (544, 1360), (482, 1205), (514, 1285), (546, 1365), (717, 1195), (765, 1275), (813, 1355), (720, 1200), (768, 1280), (816, 1360), (723, 1205), (771, 1285), (819, 1365), (956, 1195), (1020, 1275), (1084, 1355), (960, 1200), (1024, 1280), (1088, 1360), (964, 1205), (1028, 1285), (1092, 1365), (239, 1434), (255, 1530), (271, 1626), (240, 1440), (256, 1536), (272, 1632), (241, 1446), (257, 1542), (273, 1638), (478, 1434), (494, 1482), (510, 1530), (526, 1578), (542, 1626), (479, 1437), (495, 1485), (511, 1533), (527, 1581), (543, 1629), (480, 1440), (496, 1488), (512, 1536), (528, 1584), (544, 1632), (481, 1443), (497, 1491), (513, 1539), (529, 1587), (545, 1635), (482, 1446), (498, 1494), (514, 1542), (530, 1590), (546, 1638), (717, 1434), (733, 1466), (749, 1498), (765, 1530), (781, 1562), (797, 1594), (813, 1626), (718, 1436), (734, 1468), (750, 1500), (766, 1532), (782, 1564), (798, 1596), (814, 1628), (719, 1438), (735, 1470), (751, 1502), (767, 1534), (783, 1566), (799, 1598), (815, 1630), (720, 1440), (736, 1472), (752, 1504), (768, 1536), (784, 1568), (800, 1600), (816, 1632), (721, 1442), (737, 1474), (753, 1506), (769, 1538), (785, 1570), (801, 1602), (817, 1634), (722, 1444), (738, 1476), (754, 1508), (770, 1540), (786, 1572), (802, 1604), (818, 1636), (723, 1446), (739, 1478), (755, 1510), (771, 1542), (787, 1574), (803, 1606), (819, 1638), (956, 1434), (988, 1482), (1020, 1530), (1052, 1578), (1084, 1626), (958, 1437), (990, 1485), (1022, 1533), (1054, 1581), (1086, 1629), (960, 1440), (992, 1488), (1024, 1536), (1056, 1584), (1088, 1632), (962, 1443), (994, 1491), (1026, 1539), (1058, 1587), (1090, 1635), (964, 1446), (996, 1494), (1028, 1542), (1060, 1590), (1092, 1638), (1195, 1434), (1275, 1530), (1355, 1626), (1200, 1440), (1280, 1536), (1360, 1632), (1205, 1446), (1285, 1542), (1365, 1638)]
theorem table_eq : PaddingGeom.offsets = table := by decide +kernel
#print axioms table_eq
end Grid7.BoardBits

open Grid7.PaddingGeom
namespace Grid7.BoardBits

def covered (xs : List Point) (w : Nat) : Bool := xs.all (fun p => w.testBit (idx p))
def safeMask (w : Nat) : Bool := table.all (clear w)

theorem z_safe (xs : List Point) (w : Nat) (bounds : ∀ p ∈ xs, InGrid p)
    (mark : covered xs w = true) (safe : safeMask w = true) : ZSafe xs := by
  intro a ha b hb c hc ab bc bad
  obtain ⟨mem,u,v⟩ := z_offsets (bounds a ha) (bounds b hb) (bounds c hc) ab bc bad
  rw [table_eq] at mem
  have occ := List.all_eq_true.mp mark
  exact absent (occ a ha) (occ b hb) (occ c hc) u v ((List.all_eq_true.mp safe) _ mem)

theorem valid (xs : List Point) (z y x : Nat) (d : xs.Nodup)
    (bounded : xs.all (fun p => decide (InGrid p)) = true)
    (mz : covered xs z = true) (sz : safeMask z = true)
    (my : covered (xs.map swapY) y = true) (sy : safeMask y = true)
    (mx : covered (xs.map swapX) x = true) (sx : safeMask x = true) : Valid xs := by
  have b (p : Point) (h : p ∈ xs) : InGrid p := of_decide_eq_true (List.all_eq_true.mp bounded p h)
  have by' (p : Point) (h : p ∈ xs.map swapY) : InGrid p := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b',c,d',e,f⟩ := b q hq
    exact ⟨a,b',e,f,c,d'⟩
  have bx (p : Point) (h : p ∈ xs.map swapX) : InGrid p := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    obtain ⟨a,b',c,d',e,f⟩ := b q hq
    exact ⟨e,f,c,d',a,b'⟩
  exact ⟨d,b,triples_from xs d (all_axes xs (z_safe xs z b mz sz)
    (z_safe _ y by' my sy) (z_safe _ x bx mx sx))⟩

#print axioms z_safe
#print axioms valid
end Grid7.BoardBits

namespace Grid7.B74Wb595c5553b38aa5ab80dLite
set_option maxHeartbeats 0
set_option maxRecDepth 200000
def points : List Point := [(0, 0, 0), (0, 0, 5), (0, 1, 1), (0, 1, 3), (0, 2, 4), (0, 2, 5), (0, 3, 0), (0, 3, 4), (0, 4, 1), (0, 4, 2), (0, 5, 3), (0, 5, 6), (1, 0, 1), (1, 0, 3), (1, 1, 3), (1, 2, 2), (1, 2, 6), (1, 3, 0), (1, 4, 4), (1, 4, 5), (1, 5, 2), (1, 5, 4), (1, 6, 1), (1, 6, 5), (2, 0, 4), (2, 0, 5), (2, 1, 2), (2, 1, 6), (2, 4, 0), (2, 4, 3), (2, 5, 0), (2, 5, 3), (3, 0, 0), (3, 0, 4), (3, 1, 0), (3, 3, 6), (3, 4, 6), (3, 5, 1), (3, 5, 5), (3, 6, 3), (3, 6, 5), (4, 0, 1), (4, 0, 2), (4, 1, 4), (4, 1, 5), (4, 2, 0), (4, 2, 3), (4, 3, 6), (4, 4, 0), (4, 4, 2), (4, 6, 3), (4, 6, 6), (5, 0, 3), (5, 0, 6), (5, 1, 2), (5, 1, 4), (5, 2, 0), (5, 2, 3), (5, 3, 1), (5, 3, 5), (5, 5, 4), (5, 5, 5), (5, 6, 0), (5, 6, 2), (6, 1, 1), (6, 1, 5), (6, 3, 3), (6, 3, 5), (6, 4, 3), (6, 4, 6), (6, 5, 0), (6, 5, 2), (6, 6, 2), (6, 6, 4)]
theorem card : points.length = 74 := rfl
def w0 : Nat := 3055436911814243787979397494244258560890602762785098609492606196176328973997910594038138211185124313975264503964379934134589891235184631863892919143616031735712065324577970717232776175590209525819725765020010377295506203425447142157083450019605456916934571381112939992516056082035526087785589234515293934376182873685871802220165620729567570998837533432131013237304823045758069477121704157979920654276220104997780046433852563189266406015173171230573747612852762454460133636655876915063274602505
def w1 : Nat := 3055463136458880642653526804553206151281942058132941638348687841887055448329050866002383826419006466366588677565024086735781245239729621154252465615870345882175126854046211554907204565361989952290634040298073387950335985552202116953558289856526705605491314057667611270878865547561508033331382982514530125664878748971354976172797506335057347213649439715242370684697634460598755400624026654965256715387356620307667827914731318316276197634788883709959663698680274711312697570261194258771501776905
def w2 : Nat := 3819307066050961433419426258192631658250569608775905913468633903335044928625163833527232676815217612413505217234113701440726875131484606837526590193144589102471538775718896930439041501858265471416819391798130886692504904404037274946977480710443669706637061370131530418941774992922916419508216174250176292517294681331400076562225097456088823113954545421396393061847373504974444124655530540288068071129420415037562365288800234726585251523106745381096403254804168071410108068485421323722534027297
theorem valid_points : Valid points :=
  BoardBits.valid points w0 w1 w2 (by decide) (by decide) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem geometry : ∀ a ∈ points, ∀ b ∈ points, ∀ c ∈ points, a ≠ b → a ≠ c → b ≠ c → ¬Collinear a b c := by
  intro a ha b hb c hc ab ac bc
  exact all_distinct_triples valid_points.2.2 ha hb hc ab ac bc
theorem exists_74 : ∃ xs : List Point, xs.length = 74 ∧ xs.Nodup ∧ (∀ p ∈ xs, InGrid p) ∧ (∀ a ∈ xs, ∀ b ∈ xs, ∀ c ∈ xs, a ≠ b → a ≠ c → b ≠ c → ¬Collinear a b c) := ⟨points,card,valid_points.1,valid_points.2.1,geometry⟩
#print axioms exists_74
end Grid7.B74Wb595c5553b38aa5ab80dLite
