import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Positive square partners (OEIS A370574)

The first namespace replays the consecutive-square existence argument.
The second namespace proves the A370574 consequence and its two exceptions.
-/

namespace ConsecutiveSquareXor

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

def F (S : ℕ) (z : ℤ) : ℤ := z + (Nat.land (z.natAbs ^ 2) S : ℤ)

theorem F_same_parity_unique (S : ℕ) {a b M : ℤ}
    (ha : F S a = M) (hb : F S b = M)
    (hparity : (2 : ℤ) ∣ b - a) : a = b := by
  exact same_parity_fixed_unique
    (fun z => (Nat.land (z.natAbs ^ 2) S : ℤ))
    (fun r a b h => masked_square_strengthening r S a b h) ha hb hparity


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

lemma xor_target_additive (k s : ℕ)
    (h : (k ^ 2) ^^^ ((k + 1) ^ 2) = s) :
    2 * k + 1 + 2 * ((k ^ 2) &&& s) = s := by
  have hx : (k ^ 2) ^^^ s = (k + 1) ^ 2 := by
    rw [← h]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_xor]
    cases Nat.testBit (k ^ 2) i <;> cases Nat.testBit ((k + 1) ^ 2) i <;> rfl
  have ha := xor_add_two_land (k ^ 2) s
  rw [hx] at ha
  nlinarith

lemma xor_target_to_sum (k M s : ℕ) (hs : s = 2 * M + 1)
    (h : (k ^ 2) ^^^ ((k + 1) ^ 2) = s) :
    k + ((k ^ 2) &&& s) = M := by
  have ha := xor_target_additive k s h
  omega



lemma square_cast (z : ℤ) : ((z.natAbs ^ 2 : ℕ) : ℤ) = z ^ 2 := by
  simp [sq_abs]

lemma reverse_root (M S : ℕ) (hS : S = 2 * M + 1) (z : ℤ)
    (hz : z + (Nat.land (z.natAbs ^ 2) S : ℤ) = M) :
    (-1-z) + (Nat.land ((-1-z).natAbs ^ 2) S : ℤ) = M := by
  have hs : (S : ℤ) = 2 * (M : ℤ) + 1 := by exact_mod_cast hS
  have hxor : (z+1).natAbs ^ 2 = Nat.xor (z.natAbs ^ 2) S := by
    apply Int.natCast_inj.mp
    rw [square_cast]
    have h := congrArg (fun n : ℕ => (n : ℤ)) (xor_add_two_land (z.natAbs ^ 2) S)
    push_cast at h
    rw [sq_abs] at h
    change (Nat.xor (z.natAbs ^ 2) S : ℤ) +
      2 * (Nat.land (z.natAbs ^ 2) S : ℤ) = z ^ 2 + (S : ℤ) at h
    nlinarith
  have hrev : (-1-z).natAbs ^ 2 = (z+1).natAbs ^ 2 := by
    have he : -1-z = -(z+1) := by ring
    rw [he, Int.natAbs_neg]
  have hc := congrArg (fun n : ℕ => (n : ℤ)) (xor_land_complement (z.natAbs ^ 2) S)
  push_cast at hc
  change (Nat.land (Nat.xor (z.natAbs ^ 2) S) S : ℤ) +
    (Nat.land (z.natAbs ^ 2) S : ℤ) = (S : ℤ) at hc
  rw [hrev, hxor]
  omega

theorem additive_unique (M S k l : ℕ) (hS : S = 2 * M + 1)
    (hk : k + Nat.land (k ^ 2) S = M)
    (hl : l + Nat.land (l ^ 2) S = M) : k = l := by
  have hkZ : F S (k : ℤ) = (M : ℤ) := by
    simpa [F] using congrArg (fun t : ℕ => (t : ℤ)) hk
  have hlZ : F S (l : ℤ) = (M : ℤ) := by
    simpa [F] using congrArg (fun t : ℕ => (t : ℤ)) hl
  by_cases hp : (2 : ℤ) ∣ (l : ℤ) - (k : ℤ)
  · have heq := F_same_parity_unique S hkZ hlZ hp
    exact_mod_cast heq
  · have hr : F S (-1 - (l : ℤ)) = (M : ℤ) := by
      exact reverse_root M S hS (l : ℤ) hlZ
    have hp' : (2 : ℤ) ∣ (-1 - (l : ℤ)) - (k : ℤ) := by omega
    have heq := F_same_parity_unique S hkZ hr hp'
    omega

theorem consecutive_square_xor_injective :
    Function.Injective (fun k : ℕ => Nat.xor (k ^ 2) ((k + 1) ^ 2)) := by
  intro k l h
  let S := Nat.xor (k ^ 2) ((k + 1) ^ 2)
  let M := k + Nat.land (k ^ 2) S
  have hkT : Nat.xor (k ^ 2) ((k + 1) ^ 2) = S := rfl
  have hlT : Nat.xor (l ^ 2) ((l + 1) ^ 2) = S := h.symm
  have hS : S = 2 * M + 1 := by
    have ht := xor_target_additive k S hkT
    dsimp [M]
    omega
  exact additive_unique M S k l hS
    (xor_target_to_sum k M S hS hkT) (xor_target_to_sum l M S hS hlT)

theorem odd_square_unique (n k l : ℕ)
    (hk : Nat.xor (k ^ 2) ((k + 1) ^ 2) = (2 * n + 1) ^ 2)
    (hl : Nat.xor (l ^ 2) ((l + 1) ^ 2) = (2 * n + 1) ^ 2) : k = l := by
  exact consecutive_square_xor_injective (hk.trans hl.symm)

def rootIterate (S M : ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => (M : ℤ) - (Nat.land ((rootIterate S M n).natAbs ^ 2) S : ℤ)

lemma rootIterate_residual (S M : ℕ) (hM : M % 2 = 0) (n : ℕ) :
    (2 : ℤ) ^ (n + 1) ∣ F S (rootIterate S M n) - (M : ℤ) := by
  induction n with
  | zero =>
    have hd : (2 : ℤ) ∣ (M : ℤ) := by
      exact_mod_cast (Nat.dvd_of_mod_eq_zero hM)
    simpa [rootIterate, F] using dvd_neg.mpr hd
  | succ n ih =>
    have hrec : rootIterate S M (n + 1) =
        (M : ℤ) - (Nat.land ((rootIterate S M n).natAbs ^ 2) S : ℤ) := rfl
    have hdiff : (2 : ℤ) ^ (n + 1) ∣
        rootIterate S M (n + 1) - rootIterate S M n := by
      have he : rootIterate S M (n + 1) - rootIterate S M n =
          -(F S (rootIterate S M n) - (M : ℤ)) := by
        change rootIterate S M (n + 1) - rootIterate S M n =
          -(rootIterate S M n + (Nat.land ((rootIterate S M n).natAbs ^ 2) S : ℤ) - (M : ℤ))
        omega
      rw [he]
      exact dvd_neg.mpr ih
    have hc := masked_square_strengthening n S
      (rootIterate S M n) (rootIterate S M (n + 1)) hdiff
    have he : F S (rootIterate S M (n + 1)) - (M : ℤ) =
        (Nat.land ((rootIterate S M (n + 1)).natAbs ^ 2) S : ℤ) -
        (Nat.land ((rootIterate S M n).natAbs ^ 2) S : ℤ) := by
      change rootIterate S M (n + 1) +
          (Nat.land ((rootIterate S M (n + 1)).natAbs ^ 2) S : ℤ) - (M : ℤ) =
        (Nat.land ((rootIterate S M (n + 1)).natAbs ^ 2) S : ℤ) -
        (Nat.land ((rootIterate S M n).natAbs ^ 2) S : ℤ)
      omega
    rw [he]
    exact hc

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

theorem exists_integer_root (S M : ℕ) (hM : M % 2 = 0) :
    ∃ z : ℤ, F S z = (M : ℤ) := by
  let a := rootIterate S M S
  let z := rootIterate S M (S + 1)
  have hz : z = (M : ℤ) - (Nat.land (a.natAbs ^ 2) S : ℤ) := rfl
  have hd := rootIterate_residual S M hM (S + 1)
  change (2 : ℤ) ^ (S + 2) ∣ F S z - (M : ℤ) at hd
  have he : F S z - (M : ℤ) =
      (Nat.land (z.natAbs ^ 2) S : ℤ) - (Nat.land (a.natAbs ^ 2) S : ℤ) := by
    change z + (Nat.land (z.natAbs ^ 2) S : ℤ) - (M : ℤ) =
      (Nat.land (z.natAbs ^ 2) S : ℤ) - (Nat.land (a.natAbs ^ 2) S : ℤ)
    omega
  rw [he] at hd
  have hbound : S < 2 ^ (S + 2) := by
    have h := Nat.lt_two_pow_self (n := S + 2)
    omega
  have hm := masked_values_eq_of_dvd (a.natAbs ^ 2) (z.natAbs ^ 2) S (S + 2) hbound hd
  refine ⟨z, ?_⟩
  change z + (Nat.land (z.natAbs ^ 2) S : ℤ) = (M : ℤ)
  rw [← hm]
  omega

lemma integer_root_to_natural (S M : ℕ) (hS : S = 2 * M + 1)
    (z : ℤ) (hz : F S z = (M : ℤ)) :
    ∃ k : ℕ, k + Nat.land (k ^ 2) S = M := by
  by_cases h : 0 ≤ z
  · refine ⟨z.natAbs, ?_⟩
    apply Int.natCast_inj.mp
    push_cast
    rw [abs_of_nonneg h]
    exact hz
  · let w : ℤ := -1 - z
    have hw : 0 ≤ w := by dsimp [w]; omega
    have hr : F S w = (M : ℤ) := reverse_root M S hS z hz
    refine ⟨w.natAbs, ?_⟩
    apply Int.natCast_inj.mp
    push_cast
    rw [abs_of_nonneg hw]
    exact hr

lemma sum_to_xor_target (k M S : ℕ) (hS : S = 2 * M + 1)
    (hk : k + Nat.land (k ^ 2) S = M) :
    Nat.xor (k ^ 2) ((k + 1) ^ 2) = S := by
  have ha := xor_add_two_land (k ^ 2) S
  have he : (k + 1) ^ 2 = Nat.xor (k ^ 2) S := by
    change Nat.xor (k ^ 2) S + 2 * Nat.land (k ^ 2) S = k ^ 2 + S at ha
    nlinarith
  rw [he]
  change (k ^ 2) ^^^ ((k ^ 2) ^^^ S) = S
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases Nat.testBit (k ^ 2) i <;> cases Nat.testBit S i <;> rfl

theorem consecutive_square_xor_surjective (S : ℕ) (hS : S % 4 = 1) :
    ∃ k : ℕ, Nat.xor (k ^ 2) ((k + 1) ^ 2) = S := by
  let M := (S - 1) / 2
  have he : S = 2 * M + 1 := by dsimp [M]; omega
  have hM : M % 2 = 0 := by dsimp [M]; omega
  obtain ⟨z, hz⟩ := exists_integer_root S M hM
  obtain ⟨k, hk⟩ := integer_root_to_natural S M he z hz
  exact ⟨k, sum_to_xor_target k M S he hk⟩

end ConsecutiveSquareXor

namespace A370574
open ConsecutiveSquareXor

def HasPartner (n : ℕ) : Prop :=
  ∃ k m : ℕ, 0 < k ∧ 0 < m ∧ Nat.xor (n^2) (k^2) = m^2

theorem odd_square_consecutive (n : ℕ) (hn : n % 2 = 1) :
    ∃ j : ℕ, Nat.xor (j^2) ((j+1)^2) = n^2 := by
  have h4 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  have hm : n^2 % 4 = 1 := by
    rcases h4 with h4 | h4 <;> norm_num [Nat.pow_mod, h4]
  exact consecutive_square_xor_surjective _ hm

theorem double_partner {n : ℕ} (h : HasPartner n) : HasPartner (2*n) := by
  obtain ⟨k, m, hk, hm, hxor⟩ := h
  refine ⟨2*k, 2*m, by omega, by omega, ?_⟩
  have shift_sq (a : ℕ) : a^2 <<< 2 = (2*a)^2 := by
    rw [Nat.shiftLeft_eq]
    ring
  have hshift := congrArg (fun a : ℕ => a <<< 2) hxor
  change ((n^2 ^^^ k^2) <<< 2) = m^2 <<< 2 at hshift
  rw [Nat.shiftLeft_xor_distrib, shift_sq, shift_sq, shift_sq] at hshift
  exact hshift

theorem conjecture (n : ℕ) (hn : 2 < n) : HasPartner n := by
  revert hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hp : n % 2 = 1
    · obtain ⟨j, hj⟩ := odd_square_consecutive n hp
      have hjpos : 0 < j := by
        by_contra! h
        have hz : j = 0 := by omega
        subst j
        simp at hj
        nlinarith
      refine ⟨j, j+1, hjpos, by omega, ?_⟩
      change j^2 ^^^ (j+1)^2 = n^2 at hj
      change n^2 ^^^ j^2 = (j+1)^2
      rw [Nat.xor_comm, ← hj, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · by_cases h4 : n = 4
      · subst n
        exact ⟨3, 5, by decide, by decide, by decide⟩
      · have hs : 2 < n/2 := by omega
        have hq : n/2 < n := by omega
        have hn' : 2*(n/2) = n := by omega
        rw [← hn']
        exact double_partner (ih (n/2) hq hs)

#print axioms conjecture
end A370574

namespace A370574

private theorem noSmallGap {a b : ℕ} (ha : 0 < a)
    (hd : b^2 = a^2+1 ∨ b^2 = a^2+4) : False := by
  have hab : a < b := by
    by_contra! h
    have hc := Nat.pow_le_pow_left h 2
    omega
  by_cases h : a = 1
  · subst a
    by_cases hb : b = 2
    · subst b
      norm_num at hd
    · have h3 : 3 ≤ b := by omega
      have h9 := Nat.pow_le_pow_left h3 2
      norm_num at h9 hd
      omega
  · have h2 : 2 ≤ a := by omega
    have hsq : (a+1)^2 ≤ b^2 := Nat.pow_le_pow_left (by omega) 2
    rcases hd with hd | hd <;> nlinarith

private theorem xor_left_cancel_square {n k m : ℕ} (hn : 0 < n)
    (hx : n^2 ^^^ k^2 = m^2) : k^2 ≠ m^2 := by
  intro he
  have hz : n^2 = 0 := calc
    n^2 = (n^2 ^^^ k^2) ^^^ k^2 := by
      rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
    _ = 0 := by rw [hx, ← he, Nat.xor_self]
  nlinarith

theorem no_partner_one : ¬ HasPartner 1 := by
  rintro ⟨k, m, hk, hm, hx⟩
  change 1^2 ^^^ k^2 = m^2 at hx
  have hne := xor_left_cancel_square (by decide : 0 < (1 : ℕ)) hx
  have hq := congrArg (fun x : ℕ => x / 2^1) hx
  change (1^2 ^^^ k^2) / 2^1 = m^2 / 2^1 at hq
  rw [Nat.xor_div_two_pow] at hq
  norm_num at hq
  have hd : m^2 = k^2+1 ∨ k^2 = m^2+1 := by omega
  rcases hd with hd | hd
  · exact noSmallGap hk (Or.inl hd)
  · exact noSmallGap hm (Or.inl hd)

theorem no_partner_two : ¬ HasPartner 2 := by
  rintro ⟨k, m, hk, hm, hx⟩
  change 2^2 ^^^ k^2 = m^2 at hx
  have hne := xor_left_cancel_square (by decide : 0 < (2 : ℕ)) hx
  have hq := congrArg (fun x : ℕ => x / 2^3) hx
  change (2^2 ^^^ k^2) / 2^3 = m^2 / 2^3 at hq
  rw [Nat.xor_div_two_pow] at hq
  norm_num at hq
  have hr := congrArg (fun x : ℕ => x % 2^2) hx
  change (2^2 ^^^ k^2) % 2^2 = m^2 % 2^2 at hr
  rw [Nat.xor_mod_two_pow] at hr
  norm_num at hr
  have hd : m^2 = k^2+4 ∨ k^2 = m^2+4 := by omega
  rcases hd with hd | hd
  · exact noSmallGap hk (Or.inr hd)
  · exact noSmallGap hm (Or.inr hd)

theorem hasPartner_iff {n : ℕ} (hn : 0 < n) : HasPartner n ↔ 2 < n := by
  refine ⟨?_, conjecture n⟩
  intro h
  by_contra! hf
  have h12 : n=1 ∨ n=2 := by omega
  rcases h12 with rfl | rfl
  · exact no_partner_one h
  · exact no_partner_two h

#print axioms hasPartner_iff
end A370574
