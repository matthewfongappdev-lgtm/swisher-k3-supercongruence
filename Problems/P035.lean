import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.NormNum.BigOperators
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

namespace P035

def S (p s : ℕ) : ℚ :=
  ∑ k ∈ Finset.range ((p ^ s - 1) / 2 + 1),
    (42 * (k : ℚ) + 5) * (Nat.choose (2 * k) k : ℚ) ^ 3 / 4096 ^ k

private def Q (n k : ℚ) : ℚ :=
  84*n^2 - 56*n*k + 4*k^2 + 52*n - 12*k + 5

private lemma wz_poly (n k : ℚ) :
    let u := n-k+1/2;
    let w := n+k-1/2;
    let b := 2*n-k+2;
    -Q n (k-1)*u^2 - Q n k*w*b =
      4*(n+1/2)*w*u^2 - 64*n^2*b*(b-1) := by
  dsimp [Q]
  ring

private lemma shifted_sum (P H : ℕ → ℚ) (h : H 1 = 0) (m : ℕ) :
    (∑ i ∈ Finset.range m, P (i+2) * (H (i+2) - H (i+1))) =
    P (m+1)*H (m+1) -
      ∑ i ∈ Finset.range m, H (i+1)*(P (i+2)-P (i+1)) := by
  induction m with
  | zero => simp [h]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma rectangle (F G : ℕ → ℕ → ℚ) (m N : ℕ)
    (hw : ∀ n k, F n k - F n (k+1) = G (n+1) (k+1) - G n (k+1))
    (hz : ∀ k, G 0 (k+1) = 0)
    (he : ∀ n < m, F n N = 0) :
    ∑ n ∈ Finset.range (m+1), F n 0 =
      F m N + ∑ k ∈ Finset.range N, G (m+1) (k+1) := by
  have step (k : ℕ) :
      (∑ n ∈ Finset.range (m+1), F n k) -
      (∑ n ∈ Finset.range (m+1), F n (k+1)) = G (m+1) (k+1) := by
    rw [← Finset.sum_sub_distrib]
    simp_rw [hw]
    rw [Finset.sum_range_sub (fun n => G n (k+1)), hz, sub_zero]
  simp_rw [← step]
  rw [Finset.sum_range_sub' (fun k => ∑ n ∈ Finset.range (m+1), F n k)]
  have h : (∑ n ∈ Finset.range (m+1), F n N) = F m N := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun n hn => he n (Finset.mem_range.mp hn)),
      zero_add]
  rw [h]
  ring

private def A (z : ℤ) : ℚ :=
  if z < 0 then 0 else (z.toNat.factorial : ℚ)⁻¹

private lemma A_step (z : ℤ) : A (z-1) = z * A z := by
  by_cases hz : z < 0
  · simp [A, hz, show z-1 < 0 by omega]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hz)
  cases n with
  | zero => norm_num [A]
  | succ n =>
    rw [show ((n+1 : ℕ) : ℤ)-1 = n by omega]
    simp [A, Nat.factorial_succ, mul_inv_rev, mul_left_comm,
      show (n : ℚ)+1 ≠ 0 by positivity]
    split_ifs <;> first | rfl | omega

private def H : ℕ → ℚ
  | 0 => 1
  | n+1 => (n + 1/2 : ℚ) * H n

private def h : ℤ → ℚ
  | .ofNat n => H n
  | .negSucc n => (-1 : ℚ)^(n+1) / H (n+1)

private lemma h_step (z : ℤ) : h (z+1) = (z + 1/2 : ℚ)*h z := by
  cases z with
  | ofNat n =>
    change H (n+1) = ((↑(n : ℤ) : ℚ)+1/2)*H n
    simp [H]
  | negSucc n =>
    cases n with
    | zero => norm_num [h, H, show Int.negSucc 0 + 1 = 0 by decide]
    | succ n =>
      rw [show Int.negSucc (n+1) + 1 = Int.negSucc n by omega]
      simp only [h, Int.cast_negSucc, Nat.cast_add, Nat.cast_one,
        pow_succ (-1 : ℚ) (n+1)]
      rw [show H (n+1+1) = ((n : ℚ)+1+1/2)*H (n+1) by simp [H]]
      have hn : (n : ℚ)+1+1/2 ≠ 0 := by positivity
      field_simp
      ring

private def coeff (n : ℕ) : ℚ := H n / (16^n * (n.factorial : ℚ)^2)

private lemma coeff_step (n : ℕ) :
    64*((n : ℚ)+1)^2 * coeff (n+1) = 4*(n+1/2)*coeff n := by
  simp only [coeff, H, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    pow_succ (16 : ℚ)]
  field_simp
  ring

private def L (n k : ℕ) : ℚ := (-1)^k * coeff n * h ((n : ℤ)-k)^2

private def F (n k : ℕ) : ℚ :=
  Q n k * L n k * h ((n : ℤ)+k) * A (2*(n : ℤ)-k+1)

private def G (n k : ℕ) : ℚ :=
  64*(n : ℚ)^2 * L n k * h ((n : ℤ)+k-1) * A (2*(n : ℤ)-k)

set_option maxHeartbeats 4000000 in
private lemma wz (n k : ℕ) :
    F n k - F n (k+1) = G (n+1) (k+1) - G n (k+1) := by
  let b : ℤ := 2*(n : ℤ)-k+1
  let z : ℤ := (n : ℤ)-(k+1)
  simp only [F, G, L, Nat.cast_succ]
  rw [show (n : ℤ)-k = z+1 by unfold z; omega,
    show (n : ℤ)+1-(k+1) = z+1 by unfold z; omega,
    show (n : ℤ)+1+(k+1)-1 = n+k+1 by omega,
    show (n : ℤ)+(k+1)-1 = n+k by omega,
    show (n : ℤ)+(k+1) = n+k+1 by omega,
    show 2*((n : ℤ)+1)-(k+1) = b by unfold b; omega,
    show 2*(n : ℤ)-(k+1)+1 = b-1 by unfold b; omega,
    show 2*(n : ℤ)-(k+1) = b-1-1 by unfold b; omega,
    A_step (b-1), A_step b, h_step z, h_step ((n : ℤ)+k)]
  have hp := congrArg (fun x : ℚ => x * L n (k+1) * h ((n : ℤ)+k) * A b)
    (wz_poly n (k+1))
  simp only [L, add_sub_cancel_right] at hp
  dsimp [b, z] at *
  push_cast at *
  rw [pow_succ (-1 : ℚ) k] at *
  linear_combination hp - ((-1 : ℚ)^k * (-1) *
    (↑n - (↑k + 1) + 1/2)^2 * h ((n : ℤ)-(k+1))^2 *
    (↑n + ↑k + 1/2) * h ((n : ℤ)+k) * A (2*(n : ℤ)-k+1)) * coeff_step n

private lemma wz_sum (m : ℕ) :
    ∑ n ∈ Finset.range (m+1), F n 0 =
      F m (2*m+1) + ∑ k ∈ Finset.range (2*m+1), G (m+1) (k+1) := by
  apply rectangle F G m (2*m+1) wz
  · intro k
    simp [G]
  · intro n hn
    have hz : 2*(n : ℤ)-↑(2*m+1 : ℕ)+1 < 0 := by omega
    unfold F A
    rw [if_pos hz, mul_zero]

private lemma double_fact (n : ℕ) :
    ((2*n).factorial : ℚ) = 4^n * n.factorial * H n := by
  induction n with
  | zero => norm_num [H]
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Nat.factorial_succ,
      Nat.factorial_succ (2*n), Nat.factorial_succ n, H, pow_succ]
    push_cast
    rw [ih]
    ring

private lemma F_zero (n : ℕ) :
    F n 0 = (42*(n : ℚ)+5)*(Nat.choose (2*n) n : ℚ)^3 / 4096^n := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2*n by omega)
  rw [show 2*n-n = n by omega] at hc
  have he := congrArg (Nat.cast : ℕ → ℚ) hc
  push_cast at he
  have hf : (n.factorial : ℚ) ≠ 0 := by positivity
  have h4 : (4 : ℚ)^n ≠ 0 := by positivity
  have hh : H n = ((2*n).factorial : ℚ) / (4^n * n.factorial) :=
    (eq_div_iff (mul_ne_zero h4 hf)).mpr (by rw [double_fact]; ring)
  have ch : (Nat.choose (2*n) n : ℚ) = (↑(2*n).factorial : ℚ) / n.factorial^2 :=
    (eq_div_iff (pow_ne_zero 2 hf)).mpr (by rw [sq, ← mul_assoc]; exact he)
  have ha : A (2*(n : ℤ)-↑(0 : ℕ)+1) = (↑(2*n+1).factorial : ℚ)⁻¹ := by
    rw [show 2*(n : ℤ)-↑(0 : ℕ)+1 = ↑(2*n+1 : ℕ) by omega]
    unfold A
    rw [if_neg (by omega), Int.toNat_natCast]
  unfold F L coeff
  rw [ha, ch, Nat.factorial_succ (2*n)]
  simp only [Nat.cast_zero, sub_zero, add_zero, show h (n : ℤ) = H n by rfl,
    hh, Q, pow_zero, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  have hp : (4096 : ℚ)^n = (4^n)^4 * 16^n := by
    rw [← pow_mul, mul_comm n, pow_mul, ← mul_pow]
    norm_num
  rw [hp]
  field_simp
  ring

private lemma S_transform (p s m : ℕ) (hm : (p^s-1)/2 = m) :
    S p s = F m (2*m+1) + ∑ k ∈ Finset.range (2*m+1), G (m+1) (k+1) := by
  rw [← wz_sum, S, hm]
  simp_rw [F_zero]

private lemma G_step (m k : ℕ) :
    let N : ℚ := 2*m+1
    (N/2-k)^2 * G (m+1) (k+1) =
      -(N/2+k)*(N+1-k)*G (m+1) k := by
  let z : ℤ := (m : ℤ)-k
  let w : ℤ := (m : ℤ)+k
  let b : ℤ := 2*((m : ℤ)+1)-k
  simp only [G, L, Nat.cast_succ]
  rw [show (m : ℤ)+1-(k+1) = z by unfold z; omega,
      show (m : ℤ)+1-k = z+1 by unfold z; omega,
      show (m : ℤ)+1+(k+1)-1 = w+1 by unfold w; omega,
      show (m : ℤ)+1+k-1 = w by unfold w; omega,
      show 2*((m : ℤ)+1)-(k+1) = b-1 by unfold b; omega,
      A_step b, h_step z, h_step w, pow_succ (-1 : ℚ) k]
  dsimp [z, w, b]
  push_cast
  ring

private def B (m : ℕ) : ℚ := H m / (4^m * m.factorial)

private lemma H_pos (m : ℕ) : 0 < H m := by
  induction m with
  | zero => simp [H]
  | succ m ih => rw [H]; positivity

private lemma G_first (m : ℕ) :
    G (m+1) 1 = -(2*(m : ℚ)+1)*B m^3 := by
  have hh : H m ≠ 0 := (H_pos m).ne'
  unfold G L coeff B
  rw [show ((m+1 : ℕ) : ℤ)-↑(1 : ℕ) = m by omega,
      show ((m+1 : ℕ) : ℤ)+↑(1 : ℕ)-1 = ↑(m+1 : ℕ) by omega,
      show 2*((m+1 : ℕ) : ℤ)-↑(1 : ℕ) = ↑(2*m+1 : ℕ) by omega]
  have ha (n : ℕ) : A n = (n.factorial : ℚ)⁻¹ := by
    unfold A
    rw [if_neg (by omega), Int.toNat_natCast]
  rw [ha, show h (m : ℤ) = H m by rfl,
      show h ↑(m+1 : ℕ) = H (m+1) by rfl, H,
      Nat.factorial_succ (2*m), Nat.factorial_succ m, pow_succ (16 : ℚ),
      show (16 : ℚ)^m = (4^m)^2 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num]
  push_cast
  rw [double_fact]
  field_simp
  ring

private def C (m j : ℕ) : ℚ :=
  ∏ i ∈ Finset.range j, (1 + (2*(m : ℚ)+1)/(2*(i+1)))

private lemma H_tail (m j : ℕ) :
    H (m+j+1) = H (m+1) * j.factorial * C m j := by
  induction j with
  | zero => simp [C]
  | succ j ih =>
    rw [show m+(j+1)+1 = (m+j+1)+1 by omega, H, ih, Nat.factorial_succ]
    unfold C
    rw [Finset.prod_range_succ]
    push_cast
    have hj : (j : ℚ)+1 ≠ 0 := by positivity
    field_simp
    ring

private lemma F_last (m : ℕ) :
    F m (2*m+1) = 6*(2*(m : ℚ)+1)*B m*C m (2*m) := by
  have hh : H m ≠ 0 := (H_pos m).ne'
  have hn : (m : ℚ)+1/2 ≠ 0 := by positivity
  have hneg : h ((m : ℤ)-↑(2*m+1 : ℕ))^2 = 1 / H (m+1)^2 := by
    rw [show (m : ℤ)-↑(2*m+1 : ℕ) = Int.negSucc m by omega, h, div_pow,
        ← pow_mul, mul_comm (m+1), pow_mul]
    norm_num
  have hq : Q m ↑(2*m+1 : ℕ) = -3*(2*(m : ℚ)+1)^2 := by
    unfold Q
    push_cast
    ring
  unfold F L coeff B
  rw [hq, hneg, show 2*(m : ℤ)-↑(2*m+1 : ℕ)+1 = 0 by omega,
      show A 0 = 1 by norm_num [A],
      show (m : ℤ)+↑(2*m+1 : ℕ) = ↑(m+2*m+1 : ℕ) by omega,
      show h ↑(m+2*m+1 : ℕ) = H (m+2*m+1) by rfl, H_tail, H,
      double_fact, pow_succ (-1 : ℚ), pow_mul (-1 : ℚ),
      show (16 : ℚ)^m = (4^m)^2 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num]
  norm_num
  field_simp
  ring

private def R (N i : ℚ) := (i+N/2)*(i-N)/(N/2-i)^2
private def D (N i : ℚ) := 2*N^2/(N/2-i)^2
private def P (N : ℚ) (k : ℕ) := ∏ i ∈ Finset.range k, R N (i+1)
private def T (N : ℚ) (k : ℕ) :=
  ∑ i ∈ Finset.range k, P N i * D N (i+1)

private lemma G_prefix (m k : ℕ) :
    let N := 2*(m : ℚ)+1
    G (m+1) (k+1) * (k-N) = N^2 * B m^3 * P N k ∧
    (∑ i ∈ Finset.range (k+1), G (m+1) (i+1)) =
      N * B m^3 * (2*P N k-3+T N k) := by
  let N := 2*(m : ℚ)+1
  change G (m+1) (k+1) * (k-N) = N^2 * B m^3 * P N k ∧
    _ = N * B m^3 * (2*P N k-3+T N k)
  induction k with
  | zero =>
    simp [P, T, G_first, N]
    constructor <;> ring
  | succ k ih =>
    have hd : N/2-((k : ℚ)+1) ≠ 0 := by
      intro he
      have he' : 2*m+1 = 2*(k+1) := by
        have hq : 2*(m : ℚ)+1 = 2*(k+1) := by
          unfold N at he
          linear_combination 2*he
        exact_mod_cast hq
      omega
    have gs := G_step m (k+1)
    simp only [Nat.cast_succ] at gs
    have gg : G (m+1) (k+1+1) =
        (N/2+(k+1))* (N^2 * B m^3 * P N k) / (N/2-(k+1))^2 := by
      apply (eq_div_iff (pow_ne_zero 2 hd)).mpr
      rw [← ih.1]
      unfold N
      linear_combination gs
    have pp : P N (k+1) = P N k * R N (k+1) := Finset.prod_range_succ _ _
    have tt : T N (k+1) = T N k + P N k * D N (k+1) := Finset.sum_range_succ _ _
    rw [Finset.sum_range_succ, ih.2, gg, pp, tt, Nat.cast_succ]
    unfold R D
    generalize hx : N/2-((k : ℚ)+1) = x at hd ⊢
    constructor <;> field_simp <;> try rw [← hx]
    all_goals ring

private lemma normalized (p s m : ℕ) (hm : (p^s-1)/2 = m) :
    let N := 2*(m : ℚ)+1
    S p s = N*(6*B m*C m (2*m) + B m^3*(2*P N (2*m)-3+T N (2*m))) := by
  rw [S_transform p s m hm, F_last, (G_prefix m (2*m)).2]
  ring

private lemma B_product (m : ℕ) :
    (∏ i ∈ Finset.range (2*m), (1 - (2*(m : ℚ)+1)/2/(i+1))) =
      (-1 : ℚ)^m * B m := by
  have hh (n : ℕ) : (∏ i ∈ Finset.range n, ((i : ℚ)+1/2)) = H n := by
    induction n with
    | zero => simp [H]
    | succ n ih => rw [Finset.prod_range_succ, ih, H, mul_comm]
  have hf (n : ℕ) : (∏ i ∈ Finset.range n, ((i : ℚ)+1)) = n.factorial := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.prod_range_succ, ih, Nat.factorial_succ, mul_comm]; push_cast; rfl
  let f (i : ℕ) := (i : ℚ)+1-(2*m+1)/2
  have ha : (∏ i ∈ Finset.range m, f i) = (-1 : ℚ)^m * H m := by
    rw [← Finset.prod_range_reflect, ← hh, show (-1 : ℚ)^m = ∏ _i ∈ Finset.range m, (-1 : ℚ) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    simp only [Finset.mem_range, Finset.card_range] at hi ⊢
    unfold f
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  have hb : (∏ i ∈ Finset.range m, f (m+i)) = H m := by
    rw [← hh]
    apply Finset.prod_congr rfl
    intro i _
    unfold f
    push_cast
    ring
  trans ∏ i ∈ Finset.range (2*m), f i / ((i : ℚ)+1)
  · apply Finset.prod_congr rfl
    intro i _
    unfold f
    field_simp
  rw [Finset.prod_div_distrib, hf, double_fact, two_mul, Finset.prod_range_add, ha, hb, B]
  have hn := H_pos m
  field_simp

private def unitsBelow (p t : ℕ) :=
  (Finset.Ico 1 t).filter fun i => ¬ p ∣ i

private lemma harmonic_pair (p t : ℕ) (ht : p ∣ t) :
    2 * (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)) +
      t * (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)^2) =
    (t : ℚ)^2 * ∑ i ∈ unitsBelow p t, 1 / ((i : ℚ)^2 * (t-i : ℕ)) := by
  have refl_mem (i : ℕ) (hi : i ∈ unitsBelow p t) : t-i ∈ unitsBelow p t := by
    simp only [unitsBelow, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
    refine ⟨by omega, fun hd => hi.2 (by
      simpa [Nat.sub_sub_self hi.1.2.le] using Nat.dvd_sub ht hd)⟩
  have hr : (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)) =
      ∑ i ∈ unitsBelow p t, 1 / ((t-i : ℕ) : ℚ) := by
    symm
    apply Finset.sum_nbij' (fun i => t-i) (fun i => t-i) refl_mem refl_mem
    · intro i hi
      exact Nat.sub_sub_self (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.le
    · intro i hi
      exact Nat.sub_sub_self (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).2.le
    · intro i _
      rfl
  rw [two_mul]
  conv_lhs => lhs; rhs; rw [hr]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
  have h : (i : ℚ) ≠ 0 := by positivity
  have h' : (t : ℚ) - i ≠ 0 := sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hi₂))
  rw [Nat.cast_sub hi₂.le]
  field_simp
  <;> ring

-- Double the residue within each block of odd length q.
private def dbl (q i : ℕ) := if 2*(i%q) < q then i+i%q else i+i%q-q

private lemma dbl_spec (p q t i : ℕ) (hq : 0 < q) (hp : p ∣ q) (hc : Nat.Coprime p 2)
    (ht : q ∣ t) (hi : i ∈ unitsBelow p t) :
    dbl q i ∈ unitsBelow p t ∧ q ∣ 2*i - dbl q i ∧ dbl q i ≤ 2*i := by
  simp only [unitsBelow, Finset.mem_filter, Finset.mem_Ico] at hi ⊢
  have hm := Nat.mod_lt i hq
  have hd := Nat.mod_add_div i q
  have hb : q*(i/q) + q ≤ t := by
    rw [← Nat.mul_succ]
    exact (Nat.mul_le_mul_left q (Nat.div_lt_iff_lt_mul hq |>.mpr
      (show i < t/q*q by rw [Nat.div_mul_cancel ht]; exact hi.1.2))).trans
        (Nat.mul_div_le t q)
  have hx : q ∣ 2*i - dbl q i ∧ dbl q i ≤ 2*i ∧ dbl q i < t := by
    unfold dbl
    split
    · exact ⟨⟨i/q, by omega⟩, by omega⟩
    · exact ⟨⟨i/q+1, by rw [Nat.mul_succ]; omega⟩, by omega⟩
  have hu : ¬ p ∣ dbl q i := by
    intro hdi
    have hh := Nat.dvd_add (hp.trans hx.1) hdi
    rw [Nat.sub_add_cancel hx.2.1] at hh
    exact hi.2 (by exact Nat.Coprime.dvd_of_dvd_mul_left (by assumption) hh)
  exact ⟨⟨⟨Nat.pos_of_ne_zero (fun he => hu (by rw [he]; exact dvd_zero p)), hx.2.2⟩, hu⟩,
    hx.1, hx.2.1⟩

private lemma dbl_inj (q : ℕ) (ho : ∃ k, q = 2*k+1) : Function.Injective (dbl q) := by
  obtain ⟨k,hk⟩ := ho
  have hq : 0 < q := by omega
  have block (i : ℕ) : dbl q i / q = i / q := by
    have hm := Nat.mod_lt i hq
    have hd := Nat.mod_add_div i q
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hq, mul_comm, Nat.mul_succ]
      unfold dbl
      split <;> omega
    · rw [Nat.le_div_iff_mul_le hq, mul_comm]
      unfold dbl
      split <;> omega
  intro i j he
  have hb : i/q = j/q := by rw [← block i, he, block j]
  have hi := Nat.mod_add_div i q
  rw [hb] at hi
  have hj := Nat.mod_add_div j q
  have hmi := Nat.mod_lt i hq
  have hmj := Nat.mod_lt j hq
  unfold dbl at he
  split at he <;> split at he <;> omega

private lemma harmonic_square (p q t : ℕ) (ho : ∃ k, q = 2*k+1)
    (hp : p ∣ q) (hc : Nat.Coprime p 2) (ht : q ∣ t) :
    3 * (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)^2) =
      (q : ℚ) * ∑ i ∈ unitsBelow p t,
        (((2*i-dbl q i)/q : ℕ) : ℚ) * (2*i + (dbl q i : ℚ)) /
          ((i : ℚ)^2 * (dbl q i : ℚ)^2) := by
  have hq : 0 < q := by obtain ⟨k,hk⟩ := ho; omega
  have hs := dbl_spec p q t
  have hsub : (unitsBelow p t).image (dbl q) ⊆ unitsBelow p t := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact (hs i hq hp hc ht hi).1
  have him := Finset.eq_of_subset_of_card_le hsub
    (Finset.card_image_of_injective _ (dbl_inj q ho)).ge
  have hr : (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)^2) =
      ∑ i ∈ unitsBelow p t, 1 / (dbl q i : ℚ)^2 := by
    conv_lhs => rw [← him]
    exact Finset.sum_image (dbl_inj q ho).injOn
  rw [show (3 : ℚ) = 4-1 by norm_num, sub_mul, one_mul]
  conv_lhs => lhs; rhs; rw [hr]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨hj,hd,hl⟩ := hs i hq hp hc ht hi
  have hi' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
  have hj' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
  have hdiv := congrArg (fun n : ℕ => (n : ℚ)) (Nat.mul_div_cancel' hd)
  simp only [Nat.cast_mul, Nat.cast_sub hl, Nat.cast_ofNat] at hdiv
  rw [← mul_div_assoc, show ∀ a b c d : ℚ, a * (b * c / d) = (a*b)*c/d from fun a b c d => by ring, hdiv]
  have hn : (i : ℚ) ≠ 0 := by positivity
  have hn' : (dbl q i : ℚ) ≠ 0 := by positivity
  field_simp
  <;> ring

/-! ## p-adic bookkeeping -/

/-- `V p k x` : the p-adic norm of `x` is at most `p^(-k)`, i.e. `v_p(x) ≥ k`. -/
def V (p : ℕ) (k : ℤ) (x : ℚ) : Prop := padicNorm p x ≤ (p : ℚ) ^ (-k)

section Padic
variable {p : ℕ} [hp : Fact p.Prime]

lemma p_pos' : (0 : ℚ) < p := by exact_mod_cast hp.out.pos

lemma one_le_p' : (1 : ℚ) ≤ p := by exact_mod_cast hp.out.one_lt.le

lemma V_zero (k : ℤ) : V p k 0 := by
  unfold V; rw [padicNorm.zero]; exact zpow_nonneg p_pos'.le _

lemma V_mono {a b : ℤ} (h : a ≤ b) {x : ℚ} (hx : V p b x) : V p a x :=
  hx.trans (zpow_le_zpow_right₀ one_le_p' (by omega))

lemma V_add {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x + y) :=
  padicNorm.nonarchimedean.trans (max_le hx hy)

lemma V_neg {k : ℤ} {x : ℚ} (hx : V p k x) : V p k (-x) := by
  unfold V at *; rwa [padicNorm.neg]

lemma V_sub {k : ℤ} {x y : ℚ} (hx : V p k x) (hy : V p k y) : V p k (x - y) :=
  padicNorm.sub.trans (max_le hx hy)

lemma V_mul {a b : ℤ} {x y : ℚ} (hx : V p a x) (hy : V p b y) : V p (a + b) (x * y) := by
  unfold V at *
  rw [padicNorm.mul, neg_add, zpow_add₀ p_pos'.ne']
  exact mul_le_mul hx hy (padicNorm.nonneg _) (zpow_nonneg p_pos'.le _)

lemma V_mul' {a b k : ℤ} {x y : ℚ} (hx : V p a x) (hy : V p b y) (h : k ≤ a + b) :
    V p k (x * y) :=
  V_mono h (V_mul hx hy)

lemma V_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) {k : ℤ} (h : ∀ i ∈ s, V p k (f i)) :
    V p k (∑ i ∈ s, f i) :=
  padicNorm.sum_le' h (zpow_nonneg p_pos'.le _)

lemma V_one : V p 0 1 := by unfold V; simp [padicNorm.one]

lemma V_prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, V p 0 (f i)) :
    V p 0 (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using (V_one : V p 0 1)
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    have := V_mul (h a (Finset.mem_cons_self a s)) (ih fun i hi => h i (Finset.mem_cons_of_mem hi))
    rwa [add_zero] at this

lemma V_nat (n : ℕ) : V p 0 n := by
  unfold V; simpa using padicNorm.of_nat (p := p) n

lemma V_const_mul {k : ℤ} {c x : ℚ} (hc : V p 0 c) (hx : V p k x) : V p k (c * x) := by
  have := V_mul hc hx; rwa [zero_add] at this

lemma norm_nat_unit {n : ℕ} (h : ¬ p ∣ n) : padicNorm p n = 1 :=
  (padicNorm.nat_eq_one_iff n).mpr h

lemma V_div_unit {k : ℤ} {x u : ℚ} (hx : V p k x) (hu : padicNorm p u = 1) : V p k (x / u) := by
  unfold V at *; rwa [padicNorm.div, hu, div_one]

lemma V_of_mul_unit {k : ℤ} {x u : ℚ} (hu : padicNorm p u = 1) (h : V p k (u * x)) :
    V p k x := by
  unfold V at *; rwa [padicNorm.mul, hu, one_mul] at h

lemma norm_two (hp2 : p ≠ 2) : padicNorm p (2 : ℚ) = 1 := by
  have := norm_nat_unit (p := p) (n := 2)
    (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h))
  exact_mod_cast this

lemma norm_three (hp3 : p ≠ 3) : padicNorm p (3 : ℚ) = 1 := by
  have := norm_nat_unit (p := p) (n := 3)
    (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp h))
  exact_mod_cast this

lemma norm_sq_unit {u : ℚ} (hu : padicNorm p u = 1) : padicNorm p (u^2) = 1 := by
  rw [pow_two, padicNorm.mul, hu, one_mul]

lemma V_one_div_unit {u : ℚ} (hu : padicNorm p u = 1) : V p 0 (1 / u) :=
  V_div_unit V_one hu

lemma norm_nat_eq {n : ℕ} (hn : n ≠ 0) :
    padicNorm p n = (p : ℚ) ^ (-(multiplicity p n : ℤ)) := by
  rw [padicNorm.eq_zpow_of_ne_zero (by exact_mod_cast hn), padicValRat.of_nat]

lemma V_norm_nat (n : ℕ) : V p (multiplicity p n) n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simpa [multiplicity_zero_right] using (V_zero _ : V p 0 0)
  · unfold V; rw [norm_nat_eq hn.ne']

lemma V_ppow (a : ℕ) : V p a ((p : ℚ)^a) := by
  have := V_norm_nat (p := p) (p^a)
  rw [Nat.multiplicity_prime_pow] at this
  exact_mod_cast this

lemma V_ratio (s i : ℕ) (hi : i ≠ 0) :
    V p ((s : ℤ) - multiplicity p i) ((p : ℚ)^s / i) := by
  unfold V
  rw [padicNorm.div, show ((p : ℚ)^s) = ((p^s : ℕ) : ℚ) by push_cast; rfl,
    norm_nat_eq (pow_ne_zero _ hp.out.ne_zero), norm_nat_eq hi, Nat.multiplicity_prime_pow,
    ← zpow_sub₀ p_pos'.ne']
  apply le_of_eq; congr 1; ring

lemma val_lt {s i : ℕ} (hi0 : i ≠ 0) (hi : i < p^s) : multiplicity p i < s := by
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (pow_multiplicity_dvd p i)
  exact (Nat.pow_lt_pow_iff_right hp.out.one_lt).mp (lt_of_le_of_lt h1 hi)

lemma val_le {s i : ℕ} (hi0 : i ≠ 0) (hi : i ≤ p^s) : multiplicity p i ≤ s := by
  have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hi0) (pow_multiplicity_dvd p i)
  exact (Nat.pow_le_pow_iff_right hp.out.one_lt).mp (le_trans h1 hi)

lemma V_ratio_one {s i : ℕ} (hi0 : i ≠ 0) (hi : i < p^s) : V p 1 ((p : ℚ)^s / i) :=
  V_mono (by have := val_lt hi0 hi; omega) (V_ratio s i hi0)

lemma norm_one_add {y : ℚ} (hy : V p 1 y) : padicNorm p (1 + y) = 1 := by
  have h1 : padicNorm p y < 1 := lt_of_le_of_lt hy (by
    rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))
  rw [padicNorm.add_eq_max_of_ne (by rw [padicNorm.one]; exact h1.ne'), padicNorm.one]
  exact max_eq_left h1.le

lemma V_half (hp2 : p ≠ 2) {k : ℤ} {x : ℚ} (hx : V p k x) : V p k (x / 2) :=
  V_div_unit hx (norm_two hp2)

lemma V_unit_of_sub {k : ℤ} (hk : 1 ≤ k) {u : ℚ} (h : V p k (u - 1)) : padicNorm p u = 1 := by
  have := norm_one_add (V_mono hk h); rwa [add_sub_cancel] at this

lemma V_int_of_sub {k : ℤ} (hk : 0 ≤ k) {u : ℚ} (h : V p k (u - 1)) : V p 0 u := by
  have := V_add (V_one (p := p)) (V_mono hk h); rwa [add_sub_cancel] at this

/-! ## The functions R, D in the variable x = N/i -/

def Rp (x : ℚ) : ℚ := (1 + x/2) * (1 - x) / (1 - x/2)^2
def Dp (x : ℚ) : ℚ := 2 * x^2 / (1 - x/2)^2

lemma den_unit (hp2 : p ≠ 2) {x : ℚ} (hx : V p 1 x) : padicNorm p ((1 - x/2)^2) = 1 := by
  have : padicNorm p (1 + (-(x/2))) = 1 := norm_one_add (V_neg (V_half hp2 hx))
  rw [← sub_eq_add_neg] at this
  exact norm_sq_unit this

lemma den_ne (hp2 : p ≠ 2) {x : ℚ} (hx : V p 1 x) : 1 - x/2 ≠ 0 := by
  intro h; have := den_unit hp2 hx; rw [h] at this; simp at this

lemma V_Rp (hp2 : p ≠ 2) {x : ℚ} (hx : V p 1 x) : V p 0 (Rp x) := by
  unfold Rp
  apply V_div_unit _ (den_unit hp2 hx)
  have h1 : V p 0 (1 + x/2) := V_add V_one (V_mono (by norm_num) (V_half hp2 hx))
  have h2 : V p 0 (1 - x) := V_sub V_one (V_mono (by norm_num) hx)
  have := V_mul h1 h2; rwa [add_zero] at this

lemma V_Rp_sub (hp2 : p ≠ 2) {k : ℤ} (hk : 1 ≤ k) {x : ℚ} (hx : V p k x) :
    V p k (Rp x - 1) := by
  have hx1 : V p 1 x := V_mono hk hx
  have hd := den_ne hp2 hx1
  have e : Rp x - 1 = x * (2 - 3 * x) / 2 / 2 / (1 - x/2)^2 := by
    unfold Rp; rw [div_sub_one (pow_ne_zero 2 hd)]; congr 1; ring
  rw [e]
  apply V_div_unit _ (den_unit hp2 hx1)
  apply V_half hp2; apply V_half hp2
  have h2 : V p 0 (2 - 3 * x) := by
    have a := V_nat (p := p) 2
    have b := V_const_mul (V_nat (p := p) 3) (V_mono (show (0:ℤ) ≤ 1 by norm_num) hx1)
    push_cast at a b
    exact V_sub a b
  have := V_mul hx h2; rwa [add_zero] at this

lemma V_Dp (hp2 : p ≠ 2) {k : ℤ} (hk : 1 ≤ k) {x : ℚ} (hx : V p k x) :
    V p (2 * k) (Dp x) := by
  unfold Dp
  apply V_div_unit _ (den_unit hp2 (V_mono hk hx))
  have := V_const_mul (V_nat (p := p) 2) (V_mul hx hx)
  push_cast at this
  rw [pow_two, two_mul]; exact this

lemma V_Dp_sub (hp2 : p ≠ 2) {k : ℤ} (hk : 1 ≤ k) {x : ℚ} (hx : V p k x) :
    V p (3 * k) (Dp x - 2 * x^2) := by
  have hx1 : V p 1 x := V_mono hk hx
  have hd := den_ne hp2 hx1
  have e : Dp x - 2 * x^2 = x * x * x * (4 - x) / 2 / (1 - x/2)^2 := by
    unfold Dp
    rw [eq_div_iff (pow_ne_zero 2 hd), sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hd)]
    ring
  rw [e]
  apply V_div_unit _ (den_unit hp2 hx1)
  apply V_half hp2
  have h4 : V p 0 (4 - x) := by
    have a := V_nat (p := p) 4
    push_cast at a
    exact V_sub a (V_mono (show (0:ℤ) ≤ 1 by norm_num) hx1)
  exact V_mul' (V_mul (V_mul hx hx) hx) h4 (by omega)

/-! ## Second order expansion of a product -/

lemma expand {ι : Type*} (s : Finset ι) (y : ι → ℚ) {r : ℤ} (hr : 0 ≤ r)
    (hy : ∀ i ∈ s, V p r (y i)) :
    V p (3*r) (∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i -
        ((∑ i ∈ s, y i)^2 - ∑ i ∈ s, y i^2)/2) ∧
    V p (2*r) (∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i) ∧ V p r (∑ i ∈ s, y i) := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    refine ⟨?_, ?_, V_zero _⟩ <;> convert (V_zero _ : V p _ 0) using 2 <;> ring
  | cons a s ha ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun i hi => hy i (Finset.mem_cons_of_mem hi))
    have ya := hy a (Finset.mem_cons_self a s)
    rw [Finset.prod_cons, Finset.sum_cons, Finset.sum_cons]
    refine ⟨?_, ?_, V_add ya h3⟩
    · rw [show (1 + y a) * (∏ i ∈ s, (1 + y i)) - 1 - (y a + ∑ i ∈ s, y i) -
          ((y a + ∑ i ∈ s, y i)^2 - (y a^2 + ∑ i ∈ s, y i^2))/2 =
          (∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i -
            ((∑ i ∈ s, y i)^2 - ∑ i ∈ s, y i^2)/2) +
          y a * (∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i) by ring]
      exact V_add h1 (V_mul' ya h2 (by omega))
    · rw [show (1 + y a) * (∏ i ∈ s, (1 + y i)) - 1 - (y a + ∑ i ∈ s, y i) =
          (∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i) +
          y a * ((∏ i ∈ s, (1 + y i) - 1 - ∑ i ∈ s, y i) + ∑ i ∈ s, y i) by ring]
      exact V_add h2 (V_mul' ya (V_add (V_mono (by omega) h2) h3) (by omega))

/-! ## Harmonic sums over units -/

def H1 (p t : ℕ) : ℚ := ∑ i ∈ unitsBelow p t, 1 / (i : ℚ)
def H2 (p t : ℕ) : ℚ := ∑ i ∈ unitsBelow p t, 1 / (i : ℚ)^2

lemma unit_of_mem {t i : ℕ} (hi : i ∈ unitsBelow p t) : padicNorm p i = 1 :=
  norm_nat_unit (Finset.mem_filter.mp hi).2

lemma V_H2 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (t : ℕ) : V p (multiplicity p t) (H2 p t) := by
  rcases Nat.eq_zero_or_pos (multiplicity p t) with ha | ha
  · rw [ha]; apply V_sum; intro i hi
    exact V_one_div_unit (norm_sq_unit (unit_of_mem hi))
  · have hodd : Odd p := hp.out.odd_of_ne_two hp2
    have hq := harmonic_square p (p^multiplicity p t) t (Odd.pow hodd)
      (dvd_pow_self p ha.ne') ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2)
      (pow_multiplicity_dvd p t)
    apply V_of_mul_unit (norm_three hp3)
    unfold H2; rw [hq]
    apply V_mul' (by push_cast; exact V_ppow _) (V_sum _ _ ?_ : V p 0 _) (by simp)
    intro i hi
    have hs := dbl_spec p (p^multiplicity p t) t i (pow_pos hp.out.pos _) (dvd_pow_self p ha.ne')
      ((Nat.coprime_primes hp.out Nat.prime_two).mpr hp2) (pow_multiplicity_dvd p t) hi
    have hnum : (((2*i - dbl (p^multiplicity p t) i)/(p^multiplicity p t) : ℕ) : ℚ) *
        (2*i + (dbl (p^multiplicity p t) i : ℚ)) =
        (((2*i - dbl (p^multiplicity p t) i)/(p^multiplicity p t) *
          (2*i + dbl (p^multiplicity p t) i) : ℕ) : ℚ) := by push_cast; ring
    rw [hnum]
    apply V_div_unit (V_nat _)
    rw [padicNorm.mul, norm_sq_unit (unit_of_mem hi), norm_sq_unit (unit_of_mem hs.1), one_mul]

lemma V_H1 (hp2 : p ≠ 2) (hp3 : p ≠ 3) (t : ℕ) : V p (2 * multiplicity p t) (H1 p t) := by
  rcases Nat.eq_zero_or_pos (multiplicity p t) with ha | ha
  · rw [ha]; apply V_sum; intro i hi
    simpa using V_one_div_unit (unit_of_mem hi)
  · have hpt : p ∣ t := by
      have := dvd_pow_self p ha.ne'
      exact this.trans (pow_multiplicity_dvd p t)
    have hh := harmonic_pair p t hpt
    apply V_of_mul_unit (norm_two hp2)
    unfold H1
    rw [show 2 * (∑ i ∈ unitsBelow p t, 1 / (i : ℚ)) =
      (t : ℚ)^2 * (∑ i ∈ unitsBelow p t, 1 / ((i : ℚ)^2 * (t-i : ℕ))) -
        t * H2 p t by unfold H2; linear_combination hh]
    have ht := V_norm_nat (p := p) t
    apply V_sub
    · rw [pow_two]
      apply V_mul' (V_mul ht ht) (V_sum _ _ ?_ : V p 0 _) (by omega)
      intro i hi
      apply V_one_div_unit
      rw [padicNorm.mul, norm_sq_unit (unit_of_mem hi), one_mul]
      apply norm_nat_unit
      intro hd
      obtain ⟨⟨h1, h2⟩, h3⟩ := Finset.mem_filter.mp hi |>.imp_left Finset.mem_Ico.mp
      exact h3 (by have := Nat.dvd_sub hpt hd; rwa [Nat.sub_sub_self h2.le] at this)
    · exact V_mul' ht (V_H2 hp2 hp3 t) (by omega)

/-! ## Products over units are ≡ 1 -/

lemma unit_prod (hp2 : p ≠ 2) (hp3 : p ≠ 3) (c : ℚ) (hc : V p 0 c) (r t : ℕ)
    (ht : multiplicity p t ≤ r) :
    V p (r + 2 * multiplicity p t)
      (∏ i ∈ unitsBelow p t, (1 + c * ((p : ℚ)^r / i)) - 1) := by
  have hy : ∀ i ∈ unitsBelow p t, V p r (c * ((p : ℚ)^r / i)) := fun i hi =>
    V_const_mul hc (V_div_unit (V_ppow r) (unit_of_mem hi))
  obtain ⟨h1, -, -⟩ := expand (unitsBelow p t) (fun i => c * ((p : ℚ)^r / i))
    (by positivity) hy
  have hs : ∑ i ∈ unitsBelow p t, c * ((p : ℚ)^r / i) = c * (p : ℚ)^r * H1 p t := by
    rw [H1, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have hq : ∑ i ∈ unitsBelow p t, (c * ((p : ℚ)^r / i))^2 =
      c^2 * ((p : ℚ)^r)^2 * H2 p t := by
    rw [H2, Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  simp only [hs, hq] at h1
  set P := ∏ i ∈ unitsBelow p t, (1 + c * ((p : ℚ)^r / i))
  rw [show P - 1 = (P - 1 - c * (p : ℚ)^r * H1 p t -
      ((c * (p : ℚ)^r * H1 p t)^2 - c^2 * ((p : ℚ)^r)^2 * H2 p t)/2) +
      c * (p : ℚ)^r * H1 p t +
      ((c * (p : ℚ)^r * H1 p t)^2 - c^2 * ((p : ℚ)^r)^2 * H2 p t)/2 by ring]
  have hA : V p (r + 2 * multiplicity p t) (c * (p : ℚ)^r * H1 p t) :=
    V_mul' (V_const_mul hc (V_ppow r)) (V_H1 hp2 hp3 t) (by omega)
  refine V_add (V_add (V_mono (by omega) h1) hA) (V_half hp2 (V_sub ?_ ?_))
  · rw [pow_two]; exact V_mul' hA hA (by omega)
  · have hc2 : V p 0 (c^2) := by rw [pow_two]; exact V_const_mul hc hc
    have hp2' : V p (r + r) (((p : ℚ)^r)^2) := by
      rw [pow_two]; exact V_mul (V_ppow r) (V_ppow r)
    exact V_mul' (V_const_mul hc2 hp2') (V_H2 hp2 hp3 t) (by omega)

lemma V_half_c (hp2 : p ≠ 2) : V p 0 (1/2 : ℚ) := V_div_unit V_one (norm_two hp2)

lemma unit_prod_R (hp2 : p ≠ 2) (hp3 : p ≠ 3) (r t : ℕ) (ht : multiplicity p t ≤ r)
    (hr : 1 ≤ r) :
    V p (r + 2 * multiplicity p t) (∏ i ∈ unitsBelow p t, Rp ((p : ℚ)^r / i) - 1) := by
  have hA := unit_prod hp2 hp3 (1/2) (V_half_c hp2) r t ht
  have hB := unit_prod hp2 hp3 (-1) (V_neg V_one) r t ht
  have hC := unit_prod hp2 hp3 (-(1/2)) (V_neg (V_half_c hp2)) r t ht
  set U1 := ∏ i ∈ unitsBelow p t, (1 + 1/2 * ((p : ℚ)^r / i))
  set U2 := ∏ i ∈ unitsBelow p t, (1 + -1 * ((p : ℚ)^r / i))
  set U3 := ∏ i ∈ unitsBelow p t, (1 + -(1/2) * ((p : ℚ)^r / i))
  have hk : (1 : ℤ) ≤ r + 2 * multiplicity p t := by omega
  have hk0 : (0 : ℤ) ≤ r + 2 * multiplicity p t := by omega
  have hU3 : padicNorm p (U3^2) = 1 := norm_sq_unit (V_unit_of_sub hk hC)
  have hU3' : U3^2 ≠ 0 := by intro h; rw [h] at hU3; simp at hU3
  have e : ∏ i ∈ unitsBelow p t, Rp ((p : ℚ)^r / i) = U1 * U2 / U3^2 := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro i _; unfold Rp; ring
  rw [e, div_sub_one hU3']
  apply V_div_unit _ hU3
  rw [show U1 * U2 - U3^2 = (U1 - 1) * U2 + (U2 - 1) - (U3 - 1) * ((U3 - 1) + 2) by ring]
  have h2 : V p 0 (2 : ℚ) := by simpa using V_nat (p := p) 2
  refine V_sub (V_add (V_mul' hA (V_int_of_sub hk0 hB) (by omega)) hB)
    (V_mul' hC (V_add (V_mono hk0 hC) h2) (by omega))

/-! ## Splitting index ranges by divisibility -/

lemma filter_dvd_Ico (p l : ℕ) (hp0 : 0 < p) :
    (Finset.Ico 1 (p*l)).filter (fun i => p ∣ i) = (Finset.Ico 1 l).image (fun j => p*j) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨j, rfl⟩⟩
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp at h1
      · exact hj
    · exact Nat.lt_of_mul_lt_mul_left h2
  · rintro ⟨j, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hp0 h1, Nat.mul_lt_mul_of_pos_left h2 hp0⟩, dvd_mul_right p j⟩

lemma split_prod (f : ℕ → ℚ) (p l : ℕ) (hp0 : 0 < p) :
    ∏ i ∈ Finset.Ico 1 (p*l), f i =
      (∏ j ∈ Finset.Ico 1 l, f (p*j)) * ∏ i ∈ unitsBelow p (p*l), f i := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.Ico 1 (p*l)) (fun i => p ∣ i),
    filter_dvd_Ico p l hp0,
    Finset.prod_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  rfl

lemma split_sum (f : ℕ → ℚ) (p l : ℕ) (hp0 : 0 < p) :
    ∑ i ∈ Finset.Ico 1 (p*l), f i =
      (∑ j ∈ Finset.Ico 1 l, f (p*j)) + ∑ i ∈ unitsBelow p (p*l), f i := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 (p*l)) (fun i => p ∣ i),
    filter_dvd_Ico p l hp0,
    Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hp0 h)]
  rfl

lemma ratio_shift (r j : ℕ) (hr : 1 ≤ r) :
    (p : ℚ)^r / ((p * j : ℕ) : ℚ) = (p : ℚ)^(r-1) / j := by
  rw [show (p : ℚ)^r = p * (p : ℚ)^(r-1) by rw [← pow_succ']; congr 1; omega]
  push_cast
  exact mul_div_mul_left _ _ p_pos'.ne'

lemma split_ratio (F : ℚ → ℚ) (r j : ℕ) (hr : 1 ≤ r) :
    ∏ i ∈ Finset.Ico 1 (p*j), F ((p : ℚ)^r / i) =
      (∏ i ∈ Finset.Ico 1 j, F ((p : ℚ)^(r-1) / i)) *
        ∏ i ∈ unitsBelow p (p*j), F ((p : ℚ)^r / i) := by
  rw [split_prod _ p j hp.out.pos]
  congr 1
  apply Finset.prod_congr rfl; intro i _
  rw [ratio_shift r i hr]

/-! ## The truncated objects -/

def Lq (c N : ℚ) (n : ℕ) : ℚ := ∏ i ∈ Finset.Ico 1 n, (1 + c * (N / i))
def Pp (N : ℚ) (j : ℕ) : ℚ := ∏ i ∈ Finset.Ico 1 j, Rp (N / i)
def Tp (N : ℚ) (n : ℕ) : ℚ := ∑ j ∈ Finset.Ico 1 n, Pp N j * Dp (N / j)

lemma V_Lq (c : ℚ) (hc : V p 0 c) (s j : ℕ) (hj : j ≤ p^s) : V p 0 (Lq c ((p : ℚ)^s) j) :=
  V_prod _ _ fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    exact V_add V_one (V_const_mul hc (V_mono (by norm_num) (V_ratio_one (by omega) (by omega))))

lemma V_Pp (hp2 : p ≠ 2) (s j : ℕ) (hj : j ≤ p^s) : V p 0 (Pp ((p : ℚ)^s) j) :=
  V_prod _ _ fun i hi => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    exact V_Rp hp2 (V_ratio_one (by omega) (by omega))

lemma V_Tp (hp2 : p ≠ 2) (s : ℕ) : V p 0 (Tp ((p : ℚ)^s) (p^s)) :=
  V_sum _ _ fun j hj => by
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    exact V_mul' (V_Pp hp2 s j h2.le)
      (V_Dp hp2 le_rfl (V_ratio_one (by omega) h2)) (by norm_num)

lemma pow_split (r : ℕ) (hr : 1 ≤ r) : p^r = p * p^(r-1) := by
  rw [← pow_succ']; congr 1; omega

lemma Lq_descent (hp2 : p ≠ 2) (hp3 : p ≠ 3) (c : ℚ) (hc : V p 0 c) (r : ℕ) (hr : 1 ≤ r) :
    V p (3*r) (Lq c ((p : ℚ)^r) (p^r) - Lq c ((p : ℚ)^(r-1)) (p^(r-1))) := by
  unfold Lq
  rw [pow_split r hr, split_ratio (fun x => 1 + c * x) r _ hr]
  have hv : multiplicity p (p * p^(r-1)) = r := by
    rw [← pow_split r hr, Nat.multiplicity_prime_pow]
  have hu := unit_prod hp2 hp3 c hc r (p * p^(r-1)) (by rw [hv])
  rw [hv] at hu
  rw [show ∀ a b : ℚ, a * b - a = a * (b - 1) from fun a b => by ring]
  exact V_mul' (V_Lq c hc (r-1) _ le_rfl) hu (by omega)

lemma Pp_descent (hp2 : p ≠ 2) (hp3 : p ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    V p (3*r) (Pp ((p : ℚ)^r) (p^r) - Pp ((p : ℚ)^(r-1)) (p^(r-1))) := by
  unfold Pp
  rw [pow_split r hr, split_ratio Rp r _ hr]
  have hv : multiplicity p (p * p^(r-1)) = r := by
    rw [← pow_split r hr, Nat.multiplicity_prime_pow]
  have hu := unit_prod_R hp2 hp3 r (p * p^(r-1)) (by rw [hv]) hr
  rw [hv] at hu
  rw [show ∀ a b : ℚ, a * b - a = a * (b - 1) from fun a b => by ring]
  exact V_mul' (V_Pp hp2 (r-1) _ le_rfl) hu (by omega)

/-! ## Descent of the weighted sum -/

lemma H2_succ (p j : ℕ) (hj : 1 ≤ j) :
    H2 p (j+1) = H2 p j + (if p ∣ j then 0 else 1 / (j : ℚ)^2) := by
  unfold H2 unitsBelow
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_Ico_succ_top hj]
  split_ifs <;> simp_all

lemma H2_one (p : ℕ) : H2 p 1 = 0 := by simp [H2, unitsBelow]

lemma abel_Ico (P H : ℕ → ℚ) (h : H 1 = 0) (n : ℕ) (hn : 1 ≤ n) :
    ∑ j ∈ Finset.Ico 1 n, P (j+1) * (H (j+1) - H j) =
      P n * H n - ∑ j ∈ Finset.Ico 1 n, H j * (P (j+1) - P j) := by
  induction n, hn using Nat.le_induction with
  | base => simp [h]
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, Finset.sum_Ico_succ_top hn, ih]; ring

lemma W_bound (hp2 : p ≠ 2) (hp3 : p ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    V p r (∑ j ∈ unitsBelow p (p^r), Pp ((p : ℚ)^r) j / (j : ℚ)^2) := by
  set N : ℚ := (p : ℚ)^r
  set d : ℕ → ℚ := fun j => H2 p (j+1) - H2 p j
  have hN1 : 1 ≤ p^r := Nat.one_le_pow _ _ hp.out.pos
  have hW : ∑ j ∈ unitsBelow p (p^r), Pp N j / (j : ℚ)^2 =
      ∑ j ∈ Finset.Ico 1 (p^r), Pp N j * d j := by
    unfold unitsBelow; rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro j hj
    simp only [d]; rw [H2_succ p j (Finset.mem_Ico.mp hj).1]
    split_ifs <;> simp_all; ring
  have hstep : ∀ j ∈ Finset.Ico 1 (p^r), Pp N (j+1) = Pp N j * Rp (N / j) := by
    intro j hj; exact Finset.prod_Ico_succ_top (Finset.mem_Ico.mp hj).1 _
  have hshift : V p r (∑ j ∈ Finset.Ico 1 (p^r), Pp N j * d j -
      ∑ j ∈ Finset.Ico 1 (p^r), Pp N (j+1) * d j) := by
    rw [← Finset.sum_sub_distrib]; apply V_sum; intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    rw [hstep j hj, show Pp N j * d j - Pp N j * Rp (N / j) * d j =
      -(Pp N j * (Rp (N / j) - 1) * d j) by ring]
    apply V_neg
    simp only [d]; rw [H2_succ p j h1]
    by_cases hd : p ∣ j
    · simp only [hd, if_true, add_zero, sub_self, mul_zero]; exact V_zero _
    · simp only [hd, if_false, add_sub_cancel_left]
      have hx : V p r (N / j) := V_div_unit (V_ppow r) (norm_nat_unit hd)
      exact V_mul' (V_const_mul (V_Pp hp2 r j h2.le) (V_Rp_sub hp2 (k := (r : ℤ)) (by omega) hx))
        (V_one_div_unit (norm_sq_unit (norm_nat_unit hd))) (by omega)
  have habel := abel_Ico (Pp N) (H2 p) (H2_one p) (p^r) hN1
  have hab : V p r (Pp N (p^r) * H2 p (p^r) -
      ∑ j ∈ Finset.Ico 1 (p^r), H2 p j * (Pp N (j+1) - Pp N j)) := by
    apply V_sub
    · have := V_H2 hp2 hp3 (p := p) (p^r)
      rw [Nat.multiplicity_prime_pow] at this
      exact V_mul' (V_Pp hp2 r _ le_rfl) this (by omega)
    · apply V_sum; intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
      rw [hstep j hj, show Pp N j * Rp (N / j) - Pp N j = Pp N j * (Rp (N / j) - 1) by ring]
      have hv := val_lt (p := p) (by omega) h2
      exact V_mul' (V_H2 hp2 hp3 j)
        (V_const_mul (V_Pp hp2 r j h2.le) (V_Rp_sub hp2 (by omega) (V_ratio r j (by omega))))
        (by omega)
  rw [hW, show ∑ j ∈ Finset.Ico 1 (p^r), Pp N j * d j =
    (∑ j ∈ Finset.Ico 1 (p^r), Pp N j * d j - ∑ j ∈ Finset.Ico 1 (p^r), Pp N (j+1) * d j) +
      ∑ j ∈ Finset.Ico 1 (p^r), Pp N (j+1) * d j by ring]
  exact V_add hshift (by simp only [d]; rw [habel]; exact hab)

lemma Tp_descent (hp2 : p ≠ 2) (hp3 : p ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    V p (3*r) (Tp ((p : ℚ)^r) (p^r) - Tp ((p : ℚ)^(r-1)) (p^(r-1))) := by
  set N : ℚ := (p : ℚ)^r
  set M : ℚ := (p : ℚ)^(r-1)
  have hW := W_bound hp2 hp3 r hr
  unfold Tp
  rw [pow_split r hr, split_sum _ p _ hp.out.pos]
  rw [← pow_split r hr]
  rw [show ∀ a b c : ℚ, a + b - c = (a - c) + b from fun a b c => by ring,
    ← Finset.sum_sub_distrib]
  apply V_add
  · apply V_sum; intro j hj
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
    have hj0 : j ≠ 0 := by omega
    have hv := val_lt (p := p) hj0 h2
    have hvp : multiplicity p (p * j) = multiplicity p j + 1 := by
      rw [Nat.multiplicity_mul hp.out.ne_zero hj0, Nat.Prime.multiplicity_self]; ring
    unfold Pp
    rw [split_ratio Rp r j hr, ratio_shift r j hr]
    have hu := unit_prod_R hp2 hp3 r (p * j) (by omega) hr
    rw [hvp] at hu
    rw [show ∀ a b c : ℚ, a * b * c - a * c = a * (b - 1) * c from fun a b c => by ring]
    have hD := V_Dp hp2 (k := (r - 1 : ℕ) - (multiplicity p j : ℤ)) (by omega)
      (V_ratio (p := p) (r-1) j hj0)
    exact V_mul' (V_const_mul (V_Pp hp2 (r-1) j h2.le) hu) hD (by omega)
  · rw [show ∑ j ∈ unitsBelow p (p^r), Pp N j * Dp (N / j) =
        ∑ j ∈ unitsBelow p (p^r), Pp N j * (Dp (N / j) - 2 * (N / j)^2) +
          2 * N^2 * ∑ j ∈ unitsBelow p (p^r), Pp N j / (j : ℚ)^2 by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _; ring]
    apply V_add
    · apply V_sum; intro j hj
      have hj' := Finset.mem_filter.mp hj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj'.1
      have hx : V p r (N / j) := V_div_unit (V_ppow r) (norm_nat_unit hj'.2)
      exact V_const_mul (V_Pp hp2 r j h2.le) (V_Dp_sub hp2 (by omega) hx)
    · have h2N : V p (2 * r) (2 * N^2) := by
        have := V_const_mul (V_nat (p := p) 2) (V_mul (V_ppow (p := p) r) (V_ppow (p := p) r))
        push_cast at this; rw [pow_two, two_mul]; exact this
      exact V_mul' h2N hW (by omega)

end Padic

/-! ## Translating the exact transformation into the x = N/i variables -/

lemma odd_ne (m x : ℕ) : (2*(m : ℚ)+1)/2 - (x : ℚ) ≠ 0 := by
  intro h
  have h' : ((2*m+1 : ℕ) : ℚ) = ((2*x : ℕ) : ℚ) := by push_cast; linarith
  have := Nat.cast_injective h'
  omega

lemma R_eq (N : ℚ) (j : ℕ) (hj : j ≠ 0) (hd : N/2 - (j : ℚ) ≠ 0) : R N j = Rp (N / j) := by
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hd' : 1 - N / j / 2 ≠ 0 := by
    rw [show 1 - N / j / 2 = -(N/2 - j) / j by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hd) hj'
  unfold R Rp
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')]
  field_simp
  ring

lemma D_eq (N : ℚ) (j : ℕ) (hj : j ≠ 0) (hd : N/2 - (j : ℚ) ≠ 0) : D N j = Dp (N / j) := by
  have hj' : (j : ℚ) ≠ 0 := by exact_mod_cast hj
  have hd' : 1 - N / j / 2 ≠ 0 := by
    rw [show 1 - N / j / 2 = -(N/2 - j) / j by field_simp; ring]
    exact div_ne_zero (neg_ne_zero.mpr hd) hj'
  unfold D Dp
  rw [div_eq_div_iff (pow_ne_zero 2 hd) (pow_ne_zero 2 hd')]
  field_simp
  ring

lemma P_eq (m k : ℕ) : P (2*(m : ℚ)+1) k = Pp (2*(m : ℚ)+1) (k+1) := by
  unfold P Pp
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl; intro i _
  have := R_eq (2*(m : ℚ)+1) (i+1) (by omega) (odd_ne m (i+1))
  push_cast at this
  rw [this]; congr 2; push_cast; ring

lemma T_eq (m k : ℕ) : T (2*(m : ℚ)+1) k = Tp (2*(m : ℚ)+1) (k+1) := by
  unfold T Tp
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl; intro i _
  rw [P_eq, add_comm 1 i]
  have := D_eq (2*(m : ℚ)+1) (i+1) (by omega) (odd_ne m (i+1))
  push_cast at this ⊢
  rw [this]

lemma C_eq (m : ℕ) : C m (2*m) = Lq (1/2) (2*(m : ℚ)+1) (2*m+1) := by
  unfold C Lq
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl; intro i _
  have hi : (1 + (i : ℚ)) ≠ 0 := by positivity
  have hi' : ((i : ℚ) + 1) ≠ 0 := by positivity
  push_cast; field_simp; ring

lemma B_eq (m : ℕ) : Lq (-(1/2)) (2*(m : ℚ)+1) (2*m+1) = (-1)^m * B m := by
  rw [← B_product]; unfold Lq
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl; intro i _
  push_cast; ring

def Y (N : ℚ) (n : ℕ) : ℚ :=
  6 * Lq (-(1/2)) N n * Lq (1/2) N n + Lq (-(1/2)) N n ^ 3 * (2 * Pp N n - 3 + Tp N n)

lemma S_Y (p s m : ℕ) (hm : (p^s-1)/2 = m) :
    S p s = (2*(m : ℚ)+1) * (-1)^m * Y (2*(m : ℚ)+1) (2*m+1) := by
  have h := normalized p s m hm
  dsimp only at h
  have hB : B m = (-1)^m * Lq (-(1/2)) (2*(m : ℚ)+1) (2*m+1) := by
    rw [B_eq, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hsq : ((-1 : ℚ)^m)^2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [h, hB, C_eq, P_eq, T_eq]
  unfold Y
  linear_combination ((2*(m : ℚ)+1) * (-1)^m * Lq (-(1/2)) (2*(m : ℚ)+1) (2*m+1) ^ 3 *
    (2 * Pp (2*(m : ℚ)+1) (2*m+1) - 3 + Tp (2*(m : ℚ)+1) (2*m+1))) * hsq

lemma S_Y' (p s : ℕ) (hodd : p % 2 = 1) :
    S p s = (p : ℚ)^s * (-1)^((p^s-1)/2) * Y ((p : ℚ)^s) (p^s) := by
  have hps : p^s % 2 = 1 := Nat.odd_iff.mp (Odd.pow (Nat.odd_iff.mpr hodd))
  have h : 2*((p^s-1)/2)+1 = p^s := by omega
  have hq : 2*(((p^s-1)/2 : ℕ) : ℚ)+1 = (p : ℚ)^s := by exact_mod_cast h
  rw [S_Y p s _ rfl, hq, h]

section Final
variable {p : ℕ} [hp : Fact p.Prime]

lemma V_int (z : ℤ) : V p 0 z := by
  unfold V; simpa using padicNorm.of_int (p := p) z

lemma Y_descent (hp2 : p ≠ 2) (hp3 : p ≠ 3) (r : ℕ) (hr : 1 ≤ r) :
    V p (3*r) (Y ((p : ℚ)^r) (p^r) - Y ((p : ℚ)^(r-1)) (p^(r-1))) := by
  have hcb : V p 0 (-(1/2) : ℚ) := V_neg (V_half_c hp2)
  have hb := Lq_descent hp2 hp3 (-(1/2)) hcb r hr
  have hc := Lq_descent hp2 hp3 (1/2) (V_half_c hp2) r hr
  have hP := Pp_descent hp2 hp3 r hr
  have hT := Tp_descent hp2 hp3 r hr
  have ib1 := V_Lq (-(1/2)) hcb r (p^r) le_rfl
  have ib0 := V_Lq (-(1/2)) hcb (r-1) (p^(r-1)) le_rfl
  have ic1 := V_Lq (1/2) (V_half_c hp2) r (p^r) le_rfl
  have iP1 := V_Pp hp2 r (p^r) le_rfl
  have iT1 := V_Tp hp2 r
  unfold Y
  set b1 := Lq (-(1/2)) ((p : ℚ)^r) (p^r)
  set b0 := Lq (-(1/2)) ((p : ℚ)^(r-1)) (p^(r-1))
  set c1 := Lq (1/2) ((p : ℚ)^r) (p^r)
  set c0 := Lq (1/2) ((p : ℚ)^(r-1)) (p^(r-1))
  set P1 := Pp ((p : ℚ)^r) (p^r)
  set P0 := Pp ((p : ℚ)^(r-1)) (p^(r-1))
  set T1 := Tp ((p : ℚ)^r) (p^r)
  set T0 := Tp ((p : ℚ)^(r-1)) (p^(r-1))
  have e : 6 * b1 * c1 + b1^3 * (2 * P1 - 3 + T1) - (6 * b0 * c0 + b0^3 * (2 * P0 - 3 + T0)) =
      6 * ((b1 - b0) * c1) + 6 * (b0 * (c1 - c0)) +
        (b1 - b0) * ((b1^2 + b1 * b0 + b0^2) * (2 * P1 - 3 + T1)) +
        b0^3 * (2 * (P1 - P0) + (T1 - T0)) := by ring
  rw [e]
  have i2 : V p 0 (2 : ℚ) := by simpa using V_nat (p := p) 2
  have i3 : V p 0 (3 : ℚ) := by simpa using V_nat (p := p) 3
  have i6 : V p 0 (6 : ℚ) := by simpa using V_nat (p := p) 6
  have iZ : V p 0 (2 * P1 - 3 + T1) := V_add (V_sub (V_const_mul i2 iP1) i3) iT1
  have iQ : V p 0 (b1^2 + b1 * b0 + b0^2) := by
    rw [pow_two, pow_two]
    exact V_add (V_add (V_const_mul ib1 ib1) (V_const_mul ib1 ib0)) (V_const_mul ib0 ib0)
  have ib3 : V p 0 (b0^3) := by
    rw [pow_three]; exact V_const_mul ib0 (V_const_mul ib0 ib0)
  refine V_add (V_add (V_add ?_ ?_) ?_) ?_
  · exact V_const_mul i6 (V_mul' hb ic1 (by omega))
  · exact V_const_mul i6 (V_const_mul ib0 hc)
  · exact V_mul' hb (V_const_mul iQ iZ) (by omega)
  · exact V_const_mul ib3 (V_add (V_const_mul i2 hP) hT)

lemma num_dvd {z : ℚ} {k : ℕ} (h : V p k z) : (p : ℤ)^k ∣ z.num := by
  have hnum : (z.num : ℚ) = z * z.den := (Rat.mul_den_eq_num z).symm
  have hle : padicNorm p (z.num : ℚ) ≤ (p : ℚ)^(-(k : ℤ)) := by
    rw [hnum, padicNorm.mul]
    calc padicNorm p z * padicNorm p (z.den : ℚ) ≤ (p : ℚ)^(-(k : ℤ)) * 1 :=
          mul_le_mul h (padicNorm.of_nat _) (padicNorm.nonneg _) (zpow_nonneg p_pos'.le _)
      _ = _ := mul_one _
  have := (padicNorm.dvd_iff_norm_le (p := p) (n := k) (z := z.num)).mpr hle
  exact_mod_cast this

end Final

theorem main_theorem :
    ∀ p r : ℕ, p.Prime → 5 < p → 0 < r →
      (p : ℤ) ^ (4 * r) ∣
        (S p r - (-1 : ℚ) ^ ((p - 1) / 2) * p * S p (r - 1)).num := by
  intro p r hpp h5 hr
  have : Fact p.Prime := ⟨hpp⟩
  have hp2 : p ≠ 2 := by omega
  have hp3 : p ≠ 3 := by omega
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hpp).resolve_left hp2
  rw [S_Y' p r hodd, S_Y' p (r-1) hodd]
  set e := (p-1)/2 with he
  set f := (p^(r-1)-1)/2 with hf
  have hsign : (-1 : ℚ)^((p^r-1)/2) = (-1)^e * (-1)^f := by
    have hpf : p^(r-1) = 2*f+1 := by
      have := Nat.odd_iff.mp (Odd.pow (n := r-1) (Nat.odd_iff.mpr hodd)); omega
    have hpe : p = 2*e+1 := by omega
    have hpr : p^r = 2*(2*e*f+e+f)+1 := by
      rw [pow_split r hr, hpf]; nth_rewrite 1 [hpe]; ring
    have : (p^r-1)/2 = 2*e*f+e+f := by
      rw [hpr, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ two_pos]
    rw [this, pow_add, pow_add, mul_assoc 2 e f, pow_mul, neg_one_sq, one_pow, one_mul]
  rw [hsign]
  apply num_dvd
  have hpq : (p : ℚ)^r = p * (p : ℚ)^(r-1) := by rw [← pow_succ']; congr 1; omega
  rw [show (p : ℚ)^r * ((-1)^e * (-1)^f) * Y ((p : ℚ)^r) (p^r) -
      (-1)^e * p * ((p : ℚ)^(r-1) * (-1)^f * Y ((p : ℚ)^(r-1)) (p^(r-1))) =
      (p : ℚ)^r * ((-1)^e * (-1)^f) * (Y ((p : ℚ)^r) (p^r) - Y ((p : ℚ)^(r-1)) (p^(r-1))) by
    rw [hpq]; ring]
  have hs : V p 0 ((-1 : ℚ)^e * (-1)^f) := by
    have := V_int (p := p) ((-1)^e * (-1)^f); push_cast at this; exact this
  exact V_mul' (V_mul (V_ppow r) hs) (Y_descent hp2 hp3 r hr) (by omega)

lemma hypotheses_satisfiable :
    ∃ p r : ℕ, p.Prime ∧ 5 < p ∧ 0 < r := by
  exact ⟨7, 1, by decide, by decide, by decide⟩

lemma level_zero (p : ℕ) : S p 0 = 5 := by simp [S]

set_option maxHeartbeats 4000000

private lemma central (k : ℕ) :
    Nat.choose (2 * k) k = (2 * k).factorial / (k.factorial * k.factorial) := by
  rw [Nat.choose_eq_factorial_div_factorial (by omega : k ≤ 2 * k),
    show 2 * k - k = k by omega]

private lemma partial_succ (f : ℕ → ℚ) (n : ℕ) (hn : n ≠ 0) :
    ∑ i ∈ Finset.range n, f i = (∑ i ∈ Finset.range (n-1), f i) + f (n-1) := by
  cases n with
  | zero => contradiction
  | succ n => exact Finset.sum_range_succ f n

lemma seven_first_residue :
    (7 : ℤ) ^ 5 ∣ (S 7 1 + 7 * S 7 0 - 2401).num := by
  norm_num [S, partial_succ, central]
  decide +kernel

lemma seven_second_residue :
    (7 : ℤ) ^ 9 ∣ (S 7 2 + 7 * S 7 1 - 34588806).num := by
  norm_num [S, partial_succ, central]
  decide +kernel

lemma thirteen_first_residue :
    (13 : ℤ) ^ 5 ∣ (S 13 1 - 13 * S 13 0 - 314171).num := by
  norm_num [S, partial_succ, central]
  decide +kernel

end P035
