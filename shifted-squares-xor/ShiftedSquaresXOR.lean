/-
Shifted square XOR: parity classification, exact image, and constructive inverse.
Research extension dated 2026-12-01. This file is independent of the September
manuscript. Elementary binary lemmas are adapted from that local certificate.
Main declarations are audited with #print axioms at the end.
-/

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace ShiftedSquaresXor

/- Elementary congruence and binary identities. -/
theorem int_eq_of_congruence_strengthening (a b : ℤ)
    (h0 : (2 : ℤ) ∣ b - a)
    (hstep : ∀ r : ℕ, (2 : ℤ) ^ (r + 1) ∣ b - a →
      (2 : ℤ) ^ (r + 2) ∣ b - a) : a = b := by
  have hall : ∀ r : ℕ, (2 : ℤ) ^ (r + 1) ∣ b - a := by
    intro r
    induction r with
    | zero => simpa using h0
    | succ r ih => exact hstep r ih
  by_contra hab
  have hne : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hd : (2 : ℕ) ^ ((b - a).natAbs + 1) ∣ (b - a).natAbs := by
    have h := Int.natAbs_dvd_natAbs.mpr (hall (b - a).natAbs)
    simpa [Int.natAbs_pow] using h
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) hd
  have hlt := Nat.lt_two_pow_self (n := (b - a).natAbs + 1)
  omega

theorem same_parity_fixed_unique (g : ℤ → ℤ)
    (hcontract : ∀ (r : ℕ) (a b : ℤ),
      (2 : ℤ) ^ (r + 1) ∣ b - a →
      (2 : ℤ) ^ (r + 2) ∣ g b - g a)
    {a b M : ℤ} (ha : a + g a = M) (hb : b + g b = M)
    (hparity : (2 : ℤ) ∣ b - a) : a = b := by
  apply int_eq_of_congruence_strengthening a b hparity
  intro r hr
  have hg := hcontract r a b hr
  have he : g b - g a = -(b - a) := by omega
  rw [he] at hg
  exact dvd_neg.mp hg

theorem square_congruence_strengthening (r : ℕ) (a b : ℤ)
    (h : (2 : ℤ) ^ (r + 1) ∣ b - a) :
    (2 : ℤ) ^ (r + 2) ∣ b ^ 2 - a ^ 2 := by
  have htwo : (2 : ℤ) ∣ b - a := by
    apply dvd_trans (show (2 : ℤ) ∣ (2 : ℤ) ^ (r + 1) from ?_) h
    refine ⟨(2 : ℤ) ^ r, ?_⟩
    rw [pow_succ]
    ring
  have hs : (2 : ℤ) ∣ b + a := by omega
  have ht := mul_dvd_mul h hs
  have he : (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
  rw [he, ← pow_succ] at ht
  exact ht

theorem land_congruence (r S a b : ℕ)
    (h : (2 : ℤ) ^ r ∣ (b : ℤ) - a) :
    (2 : ℤ) ^ r ∣ (Nat.land b S : ℤ) - (Nat.land a S : ℤ) := by
  have hm : (a : ℤ) ≡ (b : ℤ) [ZMOD (2 : ℤ)^r] := Int.modEq_iff_dvd.mpr h
  have hmn : a ≡ b [MOD 2^r] := by exact_mod_cast hm
  change a % 2^r = b % 2^r at hmn
  have hmasked : Nat.land a S % 2^r = Nat.land b S % 2^r := by
    have ha : Nat.land a S % 2^r = Nat.land (a % 2^r) (S % 2^r) := by
      apply a.and_mod_two_pow
    have hb : Nat.land b S % 2^r = Nat.land (b % 2^r) (S % 2^r) := by
      apply b.and_mod_two_pow
    rw [ha, hb, hmn]
  have hmask_int : (Nat.land a S : ℤ) ≡ (Nat.land b S : ℤ) [ZMOD (2 : ℤ)^r] := by
    exact_mod_cast hmasked
  exact hmask_int.dvd

theorem masked_square_strengthening (r S : ℕ) (a b : ℤ)
    (h : (2 : ℤ) ^ (r + 1) ∣ b - a) :
    (2 : ℤ) ^ (r + 2) ∣
      (Nat.land (b.natAbs ^ 2) S : ℤ) - (Nat.land (a.natAbs ^ 2) S : ℤ) := by
  apply land_congruence (r + 2) S (a.natAbs ^ 2) (b.natAbs ^ 2)
  simpa only [Nat.cast_pow, Int.natAbs_sq] using square_congruence_strengthening r a b h

lemma xor_add_two_land (a b : ℕ) : (a ^^^ b) + 2 * (a &&& b) = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit ba a' iha =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit bb b' _ =>
      have h := iha b'
      rw [Nat.xor_bit, Nat.land_bit]
      cases ba <;> cases bb <;>
        simp only [Nat.bit_false, Nat.bit_true, bne_self_eq_false,
          Bool.false_bne, Bool.bne_false, Bool.and_self,
          Bool.and_false, Bool.false_and] <;> omega

lemma xor_land_complement (a s : ℕ) :
    ((a ^^^ s) &&& s) + (a &&& s) = s := by
  have hx : ((a ^^^ s) &&& s) ^^^ (a &&& s) = s := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.testBit_xor]
    cases Nat.testBit a i <;> cases Nat.testBit s i <;> rfl
  have ha : ((a ^^^ s) &&& s) &&& (a &&& s) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_land, Nat.testBit_xor]
    cases Nat.testBit a i <;> cases Nat.testBit s i <;> simp
  have h := xor_add_two_land ((a ^^^ s) &&& s) (a &&& s)
  rw [hx, ha] at h
  omega

lemma square_cast (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  simp [sq_abs]

/- Odd steps: root equation, reflection, and injectivity. -/
def T (h k : ℕ) : ℕ := Nat.xor (k ^ 2) ((k + h) ^ 2)
def F (h S : ℕ) (z : ℤ) : ℤ := (h : ℤ) * z + (Nat.land (z.natAbs ^ 2) S : ℤ)

lemma odd_cancel_two_pow {h : ℕ} (ho : Odd h) (r : ℕ) (z : ℤ)
    (hd : (2 : ℤ)^r ∣ (h : ℤ) * z) : (2 : ℤ)^r ∣ z := by
  have hoZ : Odd (h : ℤ) := by exact_mod_cast ho
  exact hoZ.isCoprime_two.symm.pow_left.dvd_of_dvd_mul_left hd

theorem F_same_parity_unique {h : ℕ} (ho : Odd h) (S : ℕ) {a b M : ℤ}
    (ha : F h S a = M) (hb : F h S b = M)
    (hp : (2 : ℤ) ∣ b - a) : a = b := by
  apply int_eq_of_congruence_strengthening a b hp
  intro r hr
  have hd := masked_square_strengthening r S a b hr
  have he : (Nat.land (b.natAbs ^ 2) S : ℤ) - (Nat.land (a.natAbs ^ 2) S : ℤ) =
      -((h : ℤ) * (b - a)) := by
    unfold F at ha hb
    nlinarith
  rw [he] at hd
  exact odd_cancel_two_pow ho (r + 2) (b - a) (dvd_neg.mp hd)

lemma xor_cancel_left (a b : ℕ) : Nat.xor a (Nat.xor a b) = b := by
  change a ^^^ (a ^^^ b) = b
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases Nat.testBit a i <;> cases Nat.testBit b i <;> rfl

lemma root_iff (h S : ℕ) (z : ℤ) :
    Nat.xor (z.natAbs ^ 2) ((z + h).natAbs ^ 2) = S ↔
    2 * F h S z + (h : ℤ)^2 = S := by
  have ha := congrArg (fun n : ℕ => (n : ℤ)) (xor_add_two_land (z.natAbs ^ 2) S)
  push_cast at ha
  rw [sq_abs] at ha
  change (Nat.xor (z.natAbs ^ 2) S : ℤ) +
    2 * (Nat.land (z.natAbs ^ 2) S : ℤ) = z ^ 2 + (S : ℤ) at ha
  constructor
  · intro hx
    have he : Nat.xor (z.natAbs ^ 2) S = (z + h).natAbs ^ 2 := by
      rw [← hx, xor_cancel_left]
    rw [he, square_cast] at ha
    unfold F
    nlinarith
  · intro hz
    have he : (z + h).natAbs ^ 2 = Nat.xor (z.natAbs ^ 2) S := by
      apply Int.natCast_inj.mp
      rw [square_cast]
      unfold F at hz
      nlinarith
    rw [he, xor_cancel_left]

lemma reflected_root (h S : ℕ) (z : ℤ)
    (hz : 2 * F h S z + (h : ℤ)^2 = S) :
    2 * F h S (-z - h) + (h : ℤ)^2 = S := by
  apply (root_iff h S (-z-h)).mp
  have hx := (root_iff h S z).mpr hz
  have he : -z - (h : ℤ) = -(z + h) := by ring
  have hf : -z - (h : ℤ) + h = -z := by ring
  rw [hf, he, Int.natAbs_neg, Int.natAbs_neg]
  exact (Nat.xor_comm _ _).trans hx

theorem odd_step_injective {h : ℕ} (ho : Odd h) : Function.Injective (T h) := by
  intro k l hkl
  let S := T h k
  have hk : 2 * F h S (k : ℤ) + (h : ℤ)^2 = S := by
    apply (root_iff h S k).mp
    simpa only [← Nat.cast_add, Int.natAbs_natCast] using (show Nat.xor (k^2) ((k+h)^2) = S from rfl)
  have hl : 2 * F h S (l : ℤ) + (h : ℤ)^2 = S := by
    apply (root_iff h S l).mp
    simpa only [← Nat.cast_add, Int.natAbs_natCast] using (show Nat.xor (l^2) ((l+h)^2) = S from hkl.symm)
  by_cases hp : (2 : ℤ) ∣ (l : ℤ) - k
  · have eqF : F h S (l : ℤ) = F h S (k : ℤ) := by omega
    have he := F_same_parity_unique ho S rfl eqF hp
    exact_mod_cast he
  · have hr := reflected_root h S (l : ℤ) hl
    have eqF : F h S (-(l : ℤ) - h) = F h S (k : ℤ) := by omega
    have hoZ : Odd (h : ℤ) := by exact_mod_cast ho
    obtain ⟨t, ht⟩ := hoZ
    have hp' : (2 : ℤ) ∣ (-(l : ℤ) - h) - k := by omega
    have he := F_same_parity_unique ho S rfl eqF hp'
    omega

/- Even steps: explicit collisions at arbitrarily large arguments. -/
lemma xor_blocks (r A B a b : ℕ) (ha : a < 2^r) (hb : b < 2^r) :
    (2^r*A+a) ^^^ (2^r*B+b) = 2^r*(A ^^^ B)+(a ^^^ b) := by
  have hd : ((2^r*A+a) ^^^ (2^r*B+b)) / 2^r = A ^^^ B := by
    rw [Nat.xor_div_two_pow]
    simp [Nat.add_div, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Nat.not_le_of_gt ha, Nat.not_le_of_gt hb]
  have hm : ((2^r*A+a) ^^^ (2^r*B+b)) % 2^r = a ^^^ b := by
    rw [Nat.xor_mod_two_pow]
    simp [Nat.add_mod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have he := Nat.mod_add_div ((2^r*A+a) ^^^ (2^r*B+b)) (2^r)
  rw [hd, hm] at he
  omega

lemma xor_complement_pow (r h : ℕ) (hh : h < 2^r) :
    (2^r - h - 1) ^^^ (2^r - 1) = h := by
  have he : 2^r - h - 1 = 2^r - (h+1) := by omega
  rw [he]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_succ hh, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < r
  · simp only [hi, decide_true, Bool.true_and]
    cases Nat.testBit h i <;> rfl
  · have hb : Nat.testBit h i = false := by
      apply Nat.testBit_lt_two_pow
      exact lt_of_lt_of_le hh (Nat.pow_le_pow_right (by omega) (by omega))
    simp [hi, hb]

lemma xor_added_pow (r h : ℕ) (he : Even h) (hh : h+1 < 2^r) :
    (2^r+1) ^^^ (2^r+h+1) = h := by
  have ha : 1 < 2^r := by omega
  have hblocks := xor_blocks r 1 1 1 (h+1) ha hh
  simp only [mul_one, Nat.xor_self, mul_zero, zero_add] at hblocks
  rw [Nat.add_assoc]
  rw [hblocks, Nat.xor_comm, Nat.xor_one_of_odd he.add_one]
  omega

theorem even_collision_formula (h m : ℕ) (he : Even h)
    (hm : (h+1)^2 < 2^m) :
    T h (2*2^m-h-1) = h*(4*2^m+h+2) ∧
    T h (2*2^m+1) = h*(4*2^m+h+2) := by
  let B := 2^m
  have hB : 0 < B := Nat.two_pow_pos m
  have hsmall : h+1 < B := by dsimp [B]; nlinarith
  have hbase : 2^(m+2) = 4*B := by dsimp [B]; ring
  have hlow : (h+1)^2 < 2^(m+2) := by
    rw [hbase]
    change (h+1)^2 < B at hm
    nlinarith
  have hone : 1 < 2^(m+2) := by nlinarith
  have hlo : (h+1)^2 ^^^ 1 = h*(h+2) := by
    rw [Nat.xor_one_of_odd (he.add_one.pow)]
    have hpos : 1 ≤ (h+1)^2 := by nlinarith
    have hs := Nat.sub_add_cancel hpos
    nlinarith
  have hlo' : 1 ^^^ (h+1)^2 = h*(h+2) := by rw [Nat.xor_comm, hlo]
  have hminus : 2*B-h-1+h = 2*B-1 := by omega
  have hsq1 : (2*B-h-1)^2 = 2^(m+2)*(B-h-1)+(h+1)^2 := by
    rw [hbase]
    have hc : B-h-1+h+1 = B := by omega
    have hd : 2*B-h-1+h+1 = 2*B := by omega
    nlinarith
  have hsq2 : (2*B-1)^2 = 2^(m+2)*(B-1)+1 := by
    rw [hbase]
    have hc : B-1+1 = B := by omega
    have hd : 2*B-1+1 = 2*B := by omega
    nlinarith
  have hsq3 : (2*B+1)^2 = 2^(m+2)*(B+1)+1 := by rw [hbase]; ring
  have hsq4 : (2*B+1+h)^2 = 2^(m+2)*(B+h+1)+(h+1)^2 := by rw [hbase]; ring
  constructor
  · change (2*B-h-1)^2 ^^^ (2*B-h-1+h)^2 = h*(4*B+h+2)
    rw [hminus, hsq1, hsq2, xor_blocks (m+2) _ _ _ _ hlow hone]
    rw [xor_complement_pow m h (by omega), hlo, hbase]
    ring
  · change (2*B+1)^2 ^^^ (2*B+1+h)^2 = h*(4*B+h+2)
    rw [hsq3, hsq4, xor_blocks (m+2) _ _ _ _ hone hlow]
    rw [xor_added_pow m h he hsmall, hlo', hbase]
    ring

theorem step_injective_iff_odd (h : ℕ) : Function.Injective (T h) ↔ Odd h := by
  constructor
  · intro hinj
    by_contra hn
    have he : Even h := Nat.not_odd_iff_even.mp hn
    let m := (h+1)^2+1
    have hm : (h+1)^2 < 2^m := by
      have ht := Nat.lt_two_pow_self (n := m)
      dsimp [m] at *
      omega
    have hc := even_collision_formula h m he hm
    have hk := hinj (hc.1.trans hc.2.symm)
    have hp : 0 < 2^m := Nat.two_pow_pos m
    omega
  · exact odd_step_injective

theorem even_collisions_unbounded (h : ℕ) (he : Even h) (R : ℕ) :
    ∃ a b : ℕ, R < a ∧ a < b ∧ T h a = T h b := by
  let m := (h+1)^2+R+h+2
  have ht := Nat.lt_two_pow_self (n := m)
  have hm : (h+1)^2 < 2^m := by dsimp [m] at *; omega
  have hc := even_collision_formula h m he hm
  refine ⟨2*2^m-h-1, 2*2^m+1, ?_, ?_, hc.1.trans hc.2.symm⟩ <;>
    dsimp [m] at * <;> omega

/- Exact image: finite congruences and the integer divisibility obstruction. -/
lemma masked_values_eq_of_dvd (a b S r : ℕ) (hS : S < 2 ^ r)
    (h : (2 : ℤ) ^ r ∣ (Nat.land b S : ℤ) - (Nat.land a S : ℤ)) :
    Nat.land a S = Nat.land b S := by
  have hm : (Nat.land a S : ℤ) ≡ (Nat.land b S : ℤ) [ZMOD (2 : ℤ)^r] :=
    Int.modEq_iff_dvd.mpr h
  have hmn : Nat.land a S ≡ Nat.land b S [MOD 2^r] := by exact_mod_cast hm
  change Nat.land a S % 2^r = Nat.land b S % 2^r at hmn
  have ha : Nat.land a S < 2^r := lt_of_le_of_lt a.and_le_right hS
  have hb : Nat.land b S < 2^r := lt_of_le_of_lt b.and_le_right hS
  simpa only [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hmn

lemma F_mod_injective {h : ℕ} (ho : Odd h) (S L : ℕ) (a b : ℤ)
    (hp : (2 : ℤ) ∣ b-a)
    (hc : (2 : ℤ)^L ∣ F h S b - F h S a) : (2 : ℤ)^L ∣ b-a := by
  have hi : ∀ r, r+1 ≤ L → (2 : ℤ)^(r+1) ∣ b-a := by
    intro r
    induction r with
    | zero => intro _; simpa using hp
    | succ r ih =>
      intro hr
      have hd := masked_square_strengthening r S a b (ih (by omega))
      have hc' : (2 : ℤ)^(r+2) ∣ F h S b - F h S a :=
        dvd_trans (pow_dvd_pow 2 (by omega)) hc
      have hd' := dvd_sub hc' hd
      have eqn : F h S b - F h S a -
          ((Nat.land (b.natAbs^2) S : ℤ) - (Nat.land (a.natAbs^2) S : ℤ)) =
          (h : ℤ)*(b-a) := by unfold F; ring
      rw [eqn] at hd'
      exact odd_cancel_two_pow ho (r+2) (b-a) hd'
  cases L with
  | zero => simp
  | succ L => exact hi L (by omega)

lemma square_mask_eq_of_congruent (a b : ℤ) (S L : ℕ) (hS : S < 2^L)
    (hc : (2 : ℤ)^L ∣ b-a) :
    Nat.land (a.natAbs^2) S = Nat.land (b.natAbs^2) S := by
  apply masked_values_eq_of_dvd _ _ S L hS
  apply land_congruence
  have hd := hc.mul_right (b+a)
  have he : (b-a)*(b+a) = b^2-a^2 := by ring
  rw [he] at hd
  simpa only [Nat.cast_pow, Int.natAbs_sq] using hd

def naturalRepresentative (h : ℕ) (z : ℤ) : ℕ :=
  if 0 ≤ z then z.natAbs else (-z-(h : ℤ)).natAbs

lemma root_inverse_formula (h S : ℕ) (hS : h^2 ≤ S) (z : ℤ)
    (hz : 2*F h S z+(h : ℤ)^2 = S) : T h (naturalRepresentative h z) = S := by
  have convert_root : ∀ w : ℤ, 0 ≤ w → 2*F h S w+(h : ℤ)^2 = S →
      T h w.natAbs = S := by
    intro w hw hr
    have hx := (root_iff h S w).mpr hr
    have he : (w+h).natAbs = w.natAbs+h := by
      apply Int.natCast_inj.mp
      simp only [Nat.cast_add, Int.natCast_natAbs]
      rw [abs_of_nonneg hw, abs_of_nonneg (by omega : 0 ≤ w+(h : ℤ))]
    simpa only [T, he] using hx
  by_cases hn : 0 ≤ z
  · simpa [naturalRepresentative, hn] using convert_root z hn hz
  · have hw : 0 ≤ -z-(h : ℤ) := by
      by_contra hw
      have hp : 0 < z+(h : ℤ) := by omega
      have hx := (root_iff h S z).mpr hz
      have ha := congrArg (fun n : ℕ => (n : ℤ))
        (xor_add_two_land (z.natAbs^2) ((z+h).natAbs^2))
      change (Nat.xor (z.natAbs^2) ((z+h).natAbs^2) : ℤ) +
        2*(Nat.land (z.natAbs^2) ((z+h).natAbs^2) : ℤ) =
        (z.natAbs^2 : ℕ)+(↑((z+h).natAbs^2) : ℤ) at ha
      rw [hx, square_cast, square_cast] at ha
      have hs : (h : ℤ)^2 ≤ S := by exact_mod_cast hS
      have hprod := mul_neg_of_neg_of_pos (by omega : z < 0) hp
      have hland : 0 ≤ (Nat.land (z.natAbs^2) ((z+h).natAbs^2) : ℤ) := by positivity
      nlinarith
    simpa [naturalRepresentative, hn] using
      convert_root _ hw (reflected_root h S z hz)

lemma integer_root_to_nat (h S : ℕ) (hS : h^2 ≤ S) (z : ℤ)
    (hz : 2*F h S z+(h : ℤ)^2 = S) : ∃ k : ℕ, T h k = S :=
  ⟨naturalRepresentative h z, root_inverse_formula h S hS z hz⟩

theorem image_iff_divisibility {h S : ℕ} (ho : Odd h) (hS : h^2 ≤ S)
    (M a : ℤ) (L : ℕ) (hM : 2*M+(h : ℤ)^2 = S)
    (hp : (2 : ℤ) ∣ a) (hbound : S < 2^L)
    (ha : (2 : ℤ)^L ∣ F h S a-M) :
    (∃ k : ℕ, T h k = S) ↔ (h : ℤ) ∣ M-(Nat.land (a.natAbs^2) S : ℤ) := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : 2*F h S (k : ℤ)+(h : ℤ)^2 = S := by
      apply (root_iff h S k).mp
      simpa only [T, ← Nat.cast_add, Int.natAbs_natCast] using hk
    have heven : ∃ z : ℤ, (2 : ℤ) ∣ z ∧ F h S z = M := by
      by_cases hkpar : (2 : ℤ) ∣ (k : ℤ)
      · exact ⟨k, hkpar, by omega⟩
      · have hr := reflected_root h S k hk'
        have hoZ : Odd (h : ℤ) := by exact_mod_cast ho
        obtain ⟨t, ht⟩ := hoZ
        exact ⟨-(k : ℤ)-h, by omega, by omega⟩
    obtain ⟨z, hzpar, hz⟩ := heven
    have hc : (2 : ℤ)^L ∣ F h S z-F h S a := by
      rw [hz]
      convert dvd_neg.mpr ha using 1; ring
    have hd := F_mod_injective ho S L a z (dvd_sub hzpar hp) hc
    have hm := square_mask_eq_of_congruent a z S L hbound hd
    refine ⟨z, ?_⟩
    rw [hm]
    unfold F at hz
    omega
  · rintro ⟨z, hz⟩
    have hd : (2 : ℤ)^L ∣ (h : ℤ)*(z-a) := by
      have he : (h : ℤ)*(z-a) = -(F h S a-M) := by unfold F; nlinarith
      rw [he]
      exact dvd_neg.mpr ha
    have hd' := odd_cancel_two_pow ho L (z-a) hd
    have hm := square_mask_eq_of_congruent a z S L hbound hd'
    have hr : 2*F h S z+(h : ℤ)^2 = S := by
      unfold F
      rw [← hm]
      nlinarith
    exact integer_root_to_nat h S hS z hr

theorem inverse_formula {h S : ℕ} (ho : Odd h) (hS : h^2 ≤ S)
    (M a : ℤ) (L : ℕ) (hM : 2*M+(h : ℤ)^2 = S)
    (hbound : S < 2^L) (ha : (2 : ℤ)^L ∣ F h S a-M)
    (hdiv : (h : ℤ) ∣ M-(Nat.land (a.natAbs^2) S : ℤ)) :
    T h (naturalRepresentative h ((M-(Nat.land (a.natAbs^2) S : ℤ))/h)) = S := by
  let z := (M-(Nat.land (a.natAbs^2) S : ℤ))/(h : ℤ)
  have hz : (h : ℤ)*z=M-(Nat.land (a.natAbs^2) S : ℤ) := by
    exact Int.mul_ediv_cancel' hdiv
  have hd : (2 : ℤ)^L ∣ (h : ℤ)*(z-a) := by
    have he : (h : ℤ)*(z-a) = -(F h S a-M) := by unfold F; nlinarith
    rw [he]
    exact dvd_neg.mpr ha
  have hm := square_mask_eq_of_congruent a z S L hbound
    (odd_cancel_two_pow ho L (z-a) hd)
  apply root_inverse_formula h S hS z
  unfold F
  rw [← hm]
  nlinarith

/-- After n lifts, the result is the unique even root modulo 2^(n+1). -/
def liftResidue (h S : ℕ) (M : ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => let a := liftResidue h S M n
           if (2 : ℤ)^(n+2) ∣ F h S a-M then a else a+2^(n+1)

lemma lift_step {h S : ℕ} (ho : Odd h) (M a : ℤ) (n : ℕ)
    (ha : (2 : ℤ)^(n+1) ∣ F h S a-M)
    (hn : ¬ (2 : ℤ)^(n+2) ∣ F h S a-M) :
    (2 : ℤ)^(n+2) ∣ F h S (a+2^(n+1))-M := by
  obtain ⟨d, hd⟩ := ha
  have hdodd : ¬ (2 : ℤ) ∣ d := by
    rintro ⟨t, ht⟩
    apply hn
    refine ⟨t, ?_⟩
    rw [hd, ht]
    ring
  have hoZ : Odd (h : ℤ) := by exact_mod_cast ho
  obtain ⟨u, hu⟩ := hoZ
  have hs : (2 : ℤ) ∣ d+h := by omega
  have hm := masked_square_strengthening n S a (a+2^(n+1)) (by simp)
  have hq := mul_dvd_mul (dvd_refl ((2 : ℤ)^(n+1))) hs
  have he : (2 : ℤ)^(n+1)*2 = 2^(n+2) := by ring
  rw [he] at hq
  have htotal := dvd_add hq hm
  convert htotal using 1
  unfold F at hd ⊢
  nlinarith

lemma liftResidue_spec {h : ℕ} (ho : Odd h) (S : ℕ) (M : ℤ)
    (hM : (2 : ℤ) ∣ M) (n : ℕ) :
    (2 : ℤ) ∣ liftResidue h S M n ∧
    (2 : ℤ)^(n+1) ∣ F h S (liftResidue h S M n)-M ∧
    0 ≤ liftResidue h S M n ∧ liftResidue h S M n < 2^(n+1) := by
  induction n with
  | zero =>
    simpa [liftResidue, F] using (show (2 : ℤ) ∣ -M from dvd_neg.mpr hM)
  | succ n ih =>
    dsimp only [liftResidue]
    split_ifs with hn
    · refine ⟨ih.1, hn, ih.2.2.1, ?_⟩
      have hp : (0 : ℤ) < 2^(n+1) := by positivity
      have he : (2 : ℤ)^(n+1+1) = 2*2^(n+1) := by ring
      rw [he]
      omega
    · have hd : (2 : ℤ) ∣ (2 : ℤ)^(n+1) := by
        exact ⟨2^n, by ring⟩
      refine ⟨dvd_add ih.1 hd, lift_step ho M _ n ih.2.1 hn, ?_, ?_⟩
      · exact add_nonneg ih.2.2.1 (by positivity)
      · have he : (2 : ℤ)^(n+1+1) = 2*2^(n+1) := by ring
        rw [he]
        omega

theorem liftResidue_unique {h : ℕ} (ho : Odd h) (S : ℕ) (M : ℤ)
    (hM : (2 : ℤ) ∣ M) (n : ℕ) (a : ℤ)
    (hp : (2 : ℤ) ∣ a) (ha0 : 0 ≤ a) (haB : a < 2^(n+1))
    (ha : (2 : ℤ)^(n+1) ∣ F h S a-M) : a = liftResidue h S M n := by
  have hs := liftResidue_spec ho S M hM n
  have hc : (2 : ℤ)^(n+1) ∣ F h S a-F h S (liftResidue h S M n) := by
    convert dvd_sub ha hs.2.1 using 1; ring
  have hd := F_mod_injective ho S (n+1) (liftResidue h S M n) a
    (dvd_sub hp hs.1) hc
  have heq : liftResidue h S M n % (2 : ℤ)^(n+1) = a % (2 : ℤ)^(n+1) :=
    Int.modEq_iff_dvd.mpr hd
  rw [Int.emod_eq_of_lt hs.2.2.1 hs.2.2.2, Int.emod_eq_of_lt ha0 haB] at heq
  exact heq.symm

theorem image_iff_lift_divisibility {h S : ℕ} (ho : Odd h) (hS : h^2 ≤ S)
    (M : ℤ) (n : ℕ) (hM : 2*M+(h : ℤ)^2 = S) (hMeven : (2 : ℤ) ∣ M)
    (hbound : S < 2^(n+1)) :
    (∃ k : ℕ, T h k = S) ↔
      (h : ℤ) ∣ M-(Nat.land ((liftResidue h S M n).natAbs^2) S : ℤ) := by
  have hs := liftResidue_spec ho S M hMeven n
  exact image_iff_divisibility ho hS M (liftResidue h S M n) (n+1) hM hs.1 hbound hs.2.1

theorem output_lower_bound (h k : ℕ) : h^2+2*h*k ≤ T h k := by
  have hx : Nat.xor ((k : ℤ).natAbs^2) (((k : ℤ)+h).natAbs^2) = T h k := by
    simp only [T, ← Nat.cast_add, Int.natAbs_natCast]
  have hr := (root_iff h (T h k) k).mp hx
  unfold F at hr
  have hmask : (0 : ℤ) ≤ Nat.land ((k : ℤ).natAbs^2) (T h k) := by positivity
  have hZ : (h : ℤ)^2+2*h*k ≤ T h k := by nlinarith
  exact_mod_cast hZ

theorem odd_output_mod_four {h : ℕ} (ho : Odd h) (k : ℕ) : T h k % 4 = 1 := by
  have hh : h%4=1 ∨ h%4=3 := by obtain ⟨t, ht⟩ := ho; omega
  have hk : k%4=0 ∨ k%4=1 ∨ k%4=2 ∨ k%4=3 := by omega
  change (k^2 ^^^ (k+h)^2)%2^2 = 1
  rw [Nat.xor_mod_two_pow]
  norm_num only [show (2:ℕ)^2=4 by decide]
  rcases hh with hh | hh <;> rcases hk with hk | hk | hk | hk <;>
    norm_num [Nat.pow_mod, Nat.add_mod, hh, hk]

lemma target_parameters {h S : ℕ} (ho : Odd h) (hS : S%4=1) :
    2*(((S : ℤ)-(h : ℤ)^2)/2)+(h : ℤ)^2=S ∧
    (2 : ℤ) ∣ ((S : ℤ)-(h : ℤ)^2)/2 := by
  obtain ⟨t, ht⟩ := ho
  have htZ : (h : ℤ)=2*t+1 := by exact_mod_cast ht
  have hsq : (h : ℤ)^2=4*((t : ℤ)^2+t)+1 := by rw [htZ]; ring
  have hsZ : (S : ℤ)%4=1 := by exact_mod_cast hS
  omega

theorem exact_image {h S : ℕ} (ho : Odd h) (n : ℕ) (hbound : S < 2^(n+1)) :
    (∃ k : ℕ, T h k = S) ↔
    h^2 ≤ S ∧ S%4=1 ∧
    (h : ℤ) ∣ ((S : ℤ)-(h : ℤ)^2)/2 -
      (Nat.land ((liftResidue h S (((S : ℤ)-(h : ℤ)^2)/2) n).natAbs^2) S : ℤ) := by
  constructor
  · rintro ⟨k, hk⟩
    have hb : h^2 ≤ S := by have ht := output_lower_bound h k; rw [hk] at ht; omega
    have hm : S%4=1 := by rw [← hk]; exact odd_output_mod_four ho k
    have hp := target_parameters ho hm
    exact ⟨hb, hm, (image_iff_lift_divisibility ho hb _ n hp.1 hp.2 hbound).mp ⟨k, hk⟩⟩
  · rintro ⟨hb, hm, hd⟩
    have hp := target_parameters ho hm
    exact (image_iff_lift_divisibility ho hb _ n hp.1 hp.2 hbound).mpr hd

#print axioms step_injective_iff_odd
#print axioms even_collision_formula
#print axioms even_collisions_unbounded
#print axioms liftResidue_unique
#print axioms exact_image
#print axioms inverse_formula
#print axioms output_lower_bound
#print axioms odd_output_mod_four
end ShiftedSquaresXor
