import Lean

namespace DyadicCount

def blockSum (a : Nat → Nat) (d : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => blockSum a d n + (a (n+1) - a n - d)

theorem telescope (a : Nat → Nat) (d n : Nat)
    (h : ∀ i, i < n → a i + d ≤ a (i+1)) :
    blockSum a d n + a 0 + d*n = a n := by
  induction n with
  | zero => simp [blockSum]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hs := h n (by omega)
    rw [blockSum, Nat.mul_succ]
    omega

theorem tail_vanish (a : Nat → Nat) (d j n : Nat) (hj : j ≤ n)
    (h : ∀ i, j ≤ i → a (i+1) ≤ a i + d) :
    blockSum a d n = blockSum a d j := by
  induction n with
  | zero =>
    have : j = 0 := by omega
    subst j
    rfl
  | succ n ih =>
    by_cases h' : j ≤ n
    · have hs := h n h'
      rw [blockSum, ih h']
      omega
    · have : j = n + 1 := by omega
      rw [this]

theorem exact_block_sum (a : Nat → Nat) (d j n : Nat) (hj : j ≤ n)
    (h0 : a 0 = 0)
    (h₁ : ∀ i, i < j → a i + d ≤ a (i+1))
    (h₂ : ∀ i, j ≤ i → a (i+1) ≤ a i + d) :
    blockSum a d n = a j - d*j := by
  rw [tail_vanish a d j n hj h₂]
  have ht := telescope a d j h₁
  omega

theorem xor_eq_zero_iff (a b : Nat) : a ^^^ b = 0 ↔ a = b := by
  constructor
  · intro h
    calc
      a = a ^^^ (b ^^^ b) := by simp
      _ = (a ^^^ b) ^^^ b := by rw [Nat.xor_assoc]
      _ = b := by rw [h, Nat.zero_xor]
  · rintro rfl
    exact Nat.xor_self a

theorem xor_lt_dyadic_iff (u v m : Nat) :
    u ^^^ v < 2^m ↔ u / 2^m = v / 2^m := by
  have hpow : 0 < (2:Nat)^m := Nat.two_pow_pos m
  have hh := Nat.div_lt_iff_lt_mul hpow (x := u ^^^ v) (y := 1)
  simpa [Nat.xor_div_two_pow, xor_eq_zero_iff] using hh.symm

theorem xor_lt_dyadic_of_quotient_blocks (f a : Nat → Nat) (m d k : Nat)
    (h : ∀ j x, f x / 2^m = j ↔ a j ≤ x ∧ x < a (j+1)) :
    f k ^^^ f (k+d) < 2^m ↔ ∃ j, a j ≤ k ∧ k+d < a (j+1) := by
  rw [xor_lt_dyadic_iff]
  constructor
  · intro he
    refine ⟨f k / 2^m, ((h _ _).mp rfl).1, ((h _ _).mp he.symm).2⟩
  · rintro ⟨j, hl, hr⟩
    have h1 := (h j k).mpr ⟨hl, by omega⟩
    have h2 := (h j (k+d)).mpr ⟨by omega, hr⟩
    exact h1.trans h2.symm

theorem quotient_block_iff (f a : Nat → Nat) (m : Nat)
    (h : ∀ j x, a j ≤ x ↔ 2^m*j ≤ f x) :
    ∀ j x, f x / 2^m = j ↔ a j ≤ x ∧ x < a (j+1) := by
  intro j x
  have hp : 0 < (2:Nat)^m := Nat.two_pow_pos m
  have hlo := Nat.le_div_iff_mul_le hp (x := j) (y := f x)
  have hhi := Nat.div_lt_iff_lt_mul hp (x := f x) (y := j+1)
  rw [h j x, ← Nat.not_le, h (j+1) x, Nat.not_le]
  rw [Nat.mul_comm j] at hlo
  rw [Nat.mul_comm (j+1)] at hhi
  omega

def hits (f : Nat → Nat) (m d : Nat) (xs : List Nat) : Nat :=
  (xs.filter (fun k => decide (f k ^^^ f (k+d) < 2^m))).length

theorem count_one_block (f a : Nat → Nat) (m d i : Nat)
    (hm : a i ≤ a (i+1))
    (h : ∀ j x, f x / 2^m = j ↔ a j ≤ x ∧ x < a (j+1)) :
    hits f m d (List.range' (a i) (a (i+1) - a i)) = a (i+1)-a i-d := by
  let g := a (i+1)-a i-d
  let b := a (i+1)-a i-g
  have hgb : g+b = a (i+1)-a i := by dsimp [b,g]; omega
  have hr := List.range'_append_1 (s := a i) (m := g) (n := b)
  rw [hgb] at hr
  rw [← hr]
  let p := fun k => decide (f k ^^^ f (k+d) < 2^m)
  have hp : ∀ k, a i ≤ k → k < a (i+1) → (p k = true ↔ k+d < a (i+1)) := by
    intro k hl hr'
    have h1 := (h i k).mpr ⟨hl,hr'⟩
    change decide (f k ^^^ f (k+d) < 2^m) = true ↔ _
    rw [decide_eq_true_eq, xor_lt_dyadic_iff, h1, eq_comm]
    rw [h i (k+d)]
    omega
  have hyes : List.filter p (List.range' (a i) g) = List.range' (a i) g := by
    apply List.filter_eq_self.mpr
    intro k hk
    simp only [List.mem_range'_1] at hk
    apply (hp k hk.1 (by dsimp [g] at hk; omega)).mpr
    dsimp [g] at hk
    omega
  have hno : List.filter p (List.range' (a i+g) b) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro k hk
    simp only [List.mem_range'_1] at hk
    have hl : a i ≤ k := by omega
    have hh : k < a (i+1) := by omega
    intro ht
    have ht' := (hp k hl hh).mp ht
    dsimp [g] at hk
    omega
  change (List.filter p (_ ++ _)).length = g
  rw [List.filter_append, hyes, hno]
  simp

theorem count_prefix (f a : Nat → Nat) (m d n : Nat)
    (h0 : a 0 = 0)
    (hm : ∀ i, a i ≤ a (i+1))
    (h : ∀ j x, f x / 2^m = j ↔ a j ≤ x ∧ x < a (j+1)) :
    hits f m d (List.range' 0 (a n)) = blockSum a d n := by
  induction n with
  | zero => simp [hits, h0, blockSum, List.range']
  | succ n ih =>
    have hsplit : a n + (a (n+1) - a n) = a (n+1) := by have := hm n; omega
    have hr := List.range'_append_1 (s := 0) (m := a n) (n := a (n+1)-a n)
    rw [Nat.zero_add, hsplit] at hr
    rw [← hr, blockSum]
    simp only [hits, List.filter_append, List.length_append] at ih ⊢
    rw [ih]
    exact congrArg (fun z => blockSum a d n + z) (count_one_block f a m d n (hm n) h)

theorem exact_dyadic_count (f a : Nat → Nat) (m d j n : Nat) (hj : j ≤ n)
    (h0 : a 0 = 0)
    (hm : ∀ i, a i ≤ a (i+1))
    (hf : ∀ i x, a i ≤ x ↔ 2^m * i ≤ f x)
    (h₁ : ∀ i, i < j → a i+d ≤ a (i+1))
    (h₂ : ∀ i, j ≤ i → a (i+1) ≤ a i+d) :
    hits f m d (List.range' 0 (a n)) = a j - d*j := by
  rw [count_prefix f a m d n h0 hm (quotient_block_iff f a m hf)]
  exact exact_block_sum a d j n hj h0 h₁ h₂

def seekRoot (x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if x ≤ k*k then seekRoot x k else k+1

def ceilSqrt (x : Nat) : Nat := seekRoot x x

theorem seekRoot_le_iff (x k : Nat) (h : x ≤ k*k) (y : Nat) :
    seekRoot x k ≤ y ↔ x ≤ y*y := by
  induction k with
  | zero => simp at h; subst x; simp [seekRoot]
  | succ k ih =>
    rw [seekRoot]
    split
    · rename_i h'
      exact ih h'
    · rename_i h'
      constructor
      · intro hy
        exact Nat.le_trans h (Nat.mul_le_mul hy hy)
      · intro hy
        have hh : ¬ y ≤ k := fun hh => h' (Nat.le_trans hy (Nat.mul_le_mul hh hh))
        omega

theorem ceilSqrt_le_iff (x y : Nat) :
    ceilSqrt x ≤ y ↔ x ≤ y*y := by
  apply seekRoot_le_iff
  cases x with
  | zero => simp
  | succ x =>
    simpa using (Nat.mul_le_mul_left (x+1) (show 1 ≤ x+1 by omega))

theorem ceilSqrt_mono {x y : Nat} (h : x ≤ y) : ceilSqrt x ≤ ceilSqrt y :=
  (ceilSqrt_le_iff ..).mpr (Nat.le_trans h ((ceilSqrt_le_iff ..).mp (Nat.le_refl _)))

theorem ceilSqrt_mul_self (h : Nat) : ceilSqrt (h*h) = h := by
  apply Nat.le_antisymm
  · exact (ceilSqrt_le_iff ..).mpr (Nat.le_refl _)
  · rw [← Nat.not_lt]
    intro ht
    have hh : ceilSqrt (h*h) < h := ht
    have hp : ceilSqrt (h*h) * ceilSqrt (h*h) < h*h :=
      Nat.mul_lt_mul_of_lt_of_le hh (Nat.le_of_lt hh) (Nat.zero_lt_of_lt hh)
    have hq := (ceilSqrt_le_iff ..).mp (Nat.le_refl (ceilSqrt (h*h)))
    omega

def square (k : Nat) : Nat := k*k

theorem square_exact_dyadic_count (m d j : Nat)
    (hj : j ≤ 2^m)
    (h₁ : ∀ i, i < j → ceilSqrt (2^m*i)+d ≤ ceilSqrt (2^m*(i+1)))
    (h₂ : ∀ i, j ≤ i → ceilSqrt (2^m*(i+1)) ≤ ceilSqrt (2^m*i)+d) :
    hits square m d (List.range' 0 (2^m)) = ceilSqrt (2^m*j) - d*j := by
  have hv := exact_dyadic_count square (fun i => ceilSqrt (2^m*i)) m d j (2^m) hj
    (by simp [ceilSqrt,seekRoot])
    (fun _ => ceilSqrt_mono (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    (fun _ _ => ceilSqrt_le_iff ..)
    h₁ h₂
  dsimp at hv
  rw [ceilSqrt_mul_self] at hv
  exact hv

theorem sq_strict {a b : Nat} (h : a < b) : a*a < b*b :=
  Nat.mul_lt_mul_of_lt_of_le h (Nat.le_of_lt h) (Nat.zero_lt_of_lt h)

theorem dyadic_support (m d k : Nat) (hd : 0 < d)
    (hh : square k ^^^ square (k+d) < 2^m) :
    k < 2^m ∧ d*d < 2^m := by
  have he := (xor_lt_dyadic_iff _ _ _).mp hh
  have hp : 0 < (2:Nat)^m := Nat.two_pow_pos m
  have ha := Nat.mod_add_div (square k) (2^m)
  have hb := Nat.mod_add_div (square (k+d)) (2^m)
  have hrem := Nat.mod_lt (square (k+d)) hp
  rw [← he] at hb
  have hdk : k ≤ k*d := by
    simpa using (Nat.mul_le_mul_left k (show 1 ≤ d by omega))
  have hex : square (k+d) = square k + k*d + d*k + d*d := by
    simp [square, Nat.add_mul, Nat.mul_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  rw [hex] at hb hrem
  omega

theorem cutoff_width_before (H d i : Nat) (hH : d*d < H)
    (h : 4*d*d*(H*i) ≤ (H-d*d)*(H-d*d)) :
    ceilSqrt (H*i)+d ≤ ceilSqrt (H*(i+1)) := by
  let b := ceilSqrt (H*i)
  change b+d ≤ _
  by_cases hb : b = 0
  · rw [hb, Nat.zero_add]
    rw [← Nat.not_lt]
    intro hn
    have hs : ceilSqrt (H*(i+1)) * ceilSqrt (H*(i+1)) < d*d := sq_strict hn
    have hq := (ceilSqrt_le_iff ..).mp (Nat.le_refl (ceilSqrt (H*(i+1))))
    have hm : H ≤ H*(i+1) := by
      simpa using Nat.mul_le_mul_left H (show 1 ≤ i+1 by omega)
    omega
  · let t := b-1
    have ht : t+1 = b := by dsimp [t]; omega
    have hs : t*t < H*i := by
      rw [← Nat.not_le, ← ceilSqrt_le_iff]
      omega
    have hm := Nat.mul_le_mul_left (4*d*d) (Nat.le_of_lt hs)
    have hm' : (2*d*t)*(2*d*t) ≤ (H-d*d)*(H-d*d) := by
      have hid : (2*d*t)*(2*d*t) = 4*d*d*(t*t) := by
        simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show 2*2=4 by decide]
      rw [hid]
      exact Nat.le_trans hm h
    have hg : 2*d*t ≤ H-d*d := by
      rw [← Nat.not_lt]
      intro hn
      have := sq_strict hn
      omega
    have hsmall : (t+d)*(t+d) < H*(i+1) := by
      rw [Nat.mul_succ, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      rw [Nat.mul_comm t d]
      have hid : 2*d*t = d*t+d*t := by
        rw [show 2=1+1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [hid] at hg
      omega
    have hnext : t+d < ceilSqrt (H*(i+1)) := by
      rw [← Nat.not_le, ceilSqrt_le_iff]
      omega
    omega

theorem cutoff_width_after (H d i : Nat) (hH : d*d ≤ H)
    (h : (H-d*d)*(H-d*d) < 4*d*d*(H*i)) :
    ceilSqrt (H*(i+1)) ≤ ceilSqrt (H*i)+d := by
  let b := ceilSqrt (H*i)
  change _ ≤ b+d
  rw [ceilSqrt_le_iff, Nat.mul_succ, Nat.add_mul, Nat.mul_add, Nat.mul_add]
  have hs : H*i ≤ b*b := (ceilSqrt_le_iff ..).mp (Nat.le_refl b)
  have hm := Nat.mul_le_mul_left (4*d*d) hs
  have hid : (2*d*b)*(2*d*b) = 4*d*d*(b*b) := by
    simp [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm, show 2*2=4 by decide]
  rw [← hid] at hm
  have hg : H-d*d < 2*d*b := by
    rw [← Nat.not_le]
    intro hn
    have := Nat.mul_le_mul hn hn
    omega
  have hid' : 2*d*b = d*b+d*b := by
    rw [show 2=1+1 by decide, Nat.add_mul, Nat.one_mul, Nat.add_mul]
  rw [hid'] at hg
  rw [Nat.mul_comm b d]
  omega

def cutoff (H d : Nat) : Nat :=
  (H-d*d)*(H-d*d) / (4*d*d*H) + 1

theorem square_dyadic_closed_form (m d : Nat) (hd : 0 < d) :
    hits square m d (List.range' 0 (2^m)) =
      if 2^m ≤ d*d then 0
      else ceilSqrt (2^m * cutoff (2^m) d) - d * cutoff (2^m) d := by
  let H := (2:Nat)^m
  change _ = if H ≤ d*d then 0 else _
  split
  · rename_i h
    unfold hits
    suffices he : List.filter (fun k => decide (square k ^^^ square (k+d) < 2^m))
          (List.range' 0 (2^m)) = [] by simp [he]
    apply List.filter_eq_nil_iff.mpr
    intro k _ hk
    have hs := (dyadic_support m d k hd (of_decide_eq_true hk)).2
    change d*d < H at hs
    omega
  · rename_i h
    have hH : d*d < H := by omega
    have hd' : 0 < d*d := Nat.mul_pos hd hd
    have hp : 0 < H := Nat.two_pow_pos _
    let D := 4*d*d*H
    let R := (H-d*d)*(H-d*d)
    let J := cutoff H d
    have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hd) hd) hp
    have hJ : J = R / D + 1 := rfl
    have hsq : R < H*H := sq_strict (show H-d*d < H by omega)
    have hfactor : 1 ≤ 4*d*d := by
      have h1 := Nat.mul_pos (Nat.mul_pos (show 0<4 by decide) hd) hd
      omega
    have hprod : H*H ≤ H*D := by
      have hh := Nat.mul_le_mul_right (H*H) hfactor
      simpa [D, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hh
    have hlt : R / D < H := (Nat.div_lt_iff_lt_mul hD).mpr (Nat.lt_of_lt_of_le hsq hprod)
    apply square_exact_dyadic_count m d J (by change J ≤ H; omega)
    · intro i hi
      change i < J at hi
      apply cutoff_width_before H d i hH
      have hh : i ≤ R / D := by omega
      have hb := (Nat.le_div_iff_mul_le hD).mp hh
      simpa [D, R, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hb
    · intro i hi
      change J ≤ i at hi
      apply cutoff_width_after H d i (Nat.le_of_lt hH)
      have hh : R / D < i := by omega
      have hb := (Nat.div_lt_iff_lt_mul hD).mp hh
      simpa [D, R, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hb

#print axioms dyadic_support
#print axioms square_dyadic_closed_form
end DyadicCount
