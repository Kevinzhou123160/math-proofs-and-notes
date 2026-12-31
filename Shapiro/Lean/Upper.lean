import Moment

open Finset Erdos408

noncomputable section
namespace BB
namespace High


/-! An upper tail bound. We write odd primes as 2^(k+1) m + 1, m odd.
For m > 1 and 3 ∤ m, at most one of each pair of successive exponents
can give a prime. This is enough to make the sum over odd numbers contract. -/

def z : ℝ := 17 * 2^31
def t : ℝ := 17 / 32
def v (n : ℕ) : ℝ := z ^ F n / (n:ℝ)^36

def odds (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun m => ¬ 2 ∣ m)
def primes (N : ℕ) : Finset ℕ := (Icc 1 N).filter (fun p => p.Prime ∧ 2 < p)
def V (N : ℕ) : ℝ := ∑ m ∈ odds N, v m

theorem vz (n : ℕ) : 0 ≤ v n := by unfold v z; positivity

theorem v_mul (a b : ℕ) : v (a*b) = v a * v b := by
  by_cases ha : a = 0
  · simp [ha, v]
  by_cases hb : b = 0
  · simp [hb, v]
  unfold v
  rw [F_mul ha hb, pow_add, Nat.cast_mul, mul_pow, div_mul_div_comm]

theorem v_one : v 1 = 1 := by simp [v, F_one]
theorem v_two : v 2 = t := by norm_num [v, z, t, F_two]
theorem v_three : v 3 < (1:ℝ)/1000000 := by
  have hf : F 3 = 1 := by
    rw [F_prime_of_ne_two (by norm_num : Nat.Prime 3) (by decide)]
    exact F_two
  norm_num [v, z, hf]

private theorem F_dyadic (k : ℕ) : F (2^k) = k := by
  induction k with
  | zero => simp [F_one]
  | succ k ih => rw [pow_succ, F_mul (by positivity) (by decide), ih, F_two]

/-- A masked weight at one potential odd prime. -/
def c (m k : ℕ) : ℝ :=
  if Nat.Prime (2^(k+1)*m+1) then
    z^(k+1) * z^F m / ((2:ℝ)^(k+1) * m + 1)^36
  else 0

theorem cz (m k : ℕ) : 0 ≤ c m k := by
  unfold c z
  split <;> positivity

theorem c_eq {m k : ℕ} (hm : 1 ≤ m) (hp : Nat.Prime (2^(k+1)*m+1)) :
    v (2^(k+1)*m+1) = c m k := by
  have htwo : 2 ≤ 2^(k+1)*m := by
    have h : 1 ≤ 2^k*m := Nat.succ_le_of_lt (by positivity)
    rw [pow_succ', mul_assoc]
    omega
  unfold v c
  rw [if_pos hp, F_prime_of_ne_two hp (by omega), Nat.add_sub_cancel,
      F_mul (by positivity) (by omega), F_dyadic, pow_add]
  push_cast
  rfl

theorem c_le {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    c m k ≤ t^(k+1) * v m := by
  have hm' : (0:ℝ) < m := by positivity
  have hz : 0 < z := by unfold z; positivity
  have ht : 0 < t := by unfold t; positivity
  unfold c
  split
  · calc
      _ ≤ z^(k+1) * z^F m / ((2:ℝ)^(k+1) * m)^36 := by
        gcongr
        linarith
      _ = _ := by
        rw [show t = z / 2^36 by norm_num [t,z], v, div_pow, div_mul_div_comm, mul_pow,
            ← pow_mul, ← pow_mul, Nat.mul_comm (k+1)]
  · exact mul_nonneg (by positivity) (vz _)

theorem pair_le {m : ℕ} (hm : 1 < m) (hd : ¬3 ∣ m) (k : ℕ) :
    c m k + c m (k+1) ≤ t^(k+1) * v m := by
  by_cases hp : Nat.Prime (2^(k+1)*m+1)
  · have hn0 : ¬3 ∣ 2^(k+1)*m := by
      rw [Nat.prime_three.dvd_mul]
      exact not_or.mpr ⟨fun h => (by decide : ¬3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h), hd⟩
    have hbig : 2 < 2^(k+1)*m := by
      have h : m ≤ 2^k*m := Nat.le_of_dvd (by positivity) (dvd_mul_left _ _)
      rw [pow_succ', mul_assoc]
      omega
    have hn1 : ¬3 ∣ 2^(k+1)*m+1 := by rw [Nat.dvd_prime hp]; omega
    have hq : ¬ Nat.Prime (2^(k+1+1)*m+1) := by
      rw [pow_succ', mul_assoc]
      intro h
      have hn2 : ¬3 ∣ 2*(2^(k+1)*m)+1 := by rw [Nat.dvd_prime h]; omega
      let x := 2^(k+1)*m
      have hx : x % 3 < 3 := Nat.mod_lt _ (by decide)
      have ex := Nat.mod_add_div x 3
      change ¬3 ∣ x at hn0
      change ¬3 ∣ x+1 at hn1
      change ¬3 ∣ 2*x+1 at hn2
      by_cases h0 : x % 3 = 0
      · exact hn0 (Nat.dvd_of_mod_eq_zero h0)
      by_cases h1 : x % 3 = 1
      · exact hn2 ⟨2*(x/3)+1, by omega⟩
      exact hn1 ⟨x/3+1, by omega⟩
    have he : c m (k+1) = 0 := if_neg hq
    rw [he, add_zero]
    exact c_le hm.le k
  · have he : c m k = 0 := if_neg hp
    rw [he, zero_add]
    refine (c_le hm.le _).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one (by norm_num [t]) (by norm_num [t]) (by omega)) (vz _)

theorem geom (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∑ k ∈ range N, a * r^k) ≤ a / (1-r) := by
  have hid : (∑ k ∈ range N, a * r^k) * (1-r) = a * (1-r^N) := by
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, add_mul, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith), hid]
  exact mul_le_of_le_one_right ha (sub_le_self _ (by positivity))

theorem full_row {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    (∑ k ∈ range N, c m k) ≤ 2 * v m := by
  have ht : 0 ≤ t := by norm_num [t]
  calc
    _ ≤ ∑ k ∈ range N, (t * v m) * t^k := by
      refine sum_le_sum (fun k _ => (c_le hm k).trans_eq ?_)
      rw [pow_succ]
      ring
    _ ≤ (t * v m) / (1-t) := geom _ _ (mul_nonneg ht (vz _)) ht (by norm_num [t]) N
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num [t]) (vz _)

theorem good_row {m : ℕ} (hm : 1 < m) (hd : ¬3 ∣ m) (N : ℕ) :
    (∑ k ∈ range (2*N), c m k) ≤ (3:ℝ)/4 * v m := by
  have ht : 0 ≤ t := by norm_num [t]
  calc
    _ ≤ ∑ j ∈ range N, (t * v m) * (t^2)^j := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, add_assoc]
        apply add_le_add ih
        refine (pair_le hm hd (2*N)).trans_eq ?_
        rw [pow_succ, pow_mul]
        ring
    _ ≤ (t * v m) / (1-t^2) :=
      geom _ _ (mul_nonneg ht (vz _)) (sq_nonneg t) (by norm_num [t]) N
    _ ≤ _ := by
      rw [mul_div_right_comm]
      exact mul_le_mul_of_nonneg_right (by norm_num [t]) (vz _)

set_option maxHeartbeats 1000000 in
theorem one_row (N : ℕ) : (∑ k ∈ range (10+N), c 1 k) ≤ (17:ℝ)/1000 := by
  have h0 : (∑ k ∈ range 10, c 1 k) ≤ (147:ℝ)/10000 := by
    norm_num [sum_range_succ, c, F_one, z]
  rw [sum_range_add]
  have h1 : (∑ k ∈ range N, c 1 (10+k)) ≤ t^11 / (1-t) := by
    refine le_trans (b := ∑ k ∈ range N, t^11 * t^k) ?_ ?_
    · refine sum_le_sum (fun k _ => (c_le (m:=1) le_rfl (10+k)).trans_eq ?_)
      rw [v_one, mul_one, ← pow_add, show 10 + k + 1 = 11 + k by omega]
    · exact geom _ _ (by norm_num [t]) (by norm_num [t]) (by norm_num [t]) _
  refine (add_le_add h0 h1).trans ?_
  norm_num [t]


/-- An injective choice of a representation for each integer in a finite set. -/
theorem cover {α : Type*} [DecidableEq α] [Nonempty α]
    (A : Finset ℕ) (B : Finset α) (f : α → ℕ) (u : α → ℝ)
    (hu : ∀ a, 0 ≤ u a)
    (h : ∀ n ∈ A, ∃ a ∈ B, n = f a ∧ v n ≤ u a) :
    (∑ n ∈ A, v n) ≤ ∑ a ∈ B, u a := by
  classical
  choose! e he hn hw using h
  refine sum_le_sum_of_injOn e ?_ ?_ hw (fun a _ _ => hu a)
  · intro i hi j hj hij
    rw [hn i hi, hn j hj, hij]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
    exact he i hi

theorem by_factor (A B : Finset ℕ) (d : ℕ)
    (h : ∀ n ∈ A, ∃ m ∈ B, n = d * m) :
    (∑ n ∈ A, v n) ≤ v d * ∑ m ∈ B, v m := by
  rw [mul_sum]
  refine cover A B (fun m => d*m) (fun m => v d*v m)
    (fun _ => mul_nonneg (vz _) (vz _)) ?_
  intro n hn
  obtain ⟨m, hm, eq⟩ := h n hn
  exact ⟨m,hm,eq, (eq ▸ (v_mul d m).le)⟩

theorem three_mass (M : ℕ) :
    (∑ n ∈ ((odds M).erase 1).filter (fun n => 3 ∣ n), v n) ≤ v 3 * V M := by
  refine by_factor _ _ 3 ?_
  intro n hn
  obtain ⟨hs,h⟩ := mem_filter.mp hn
  obtain ⟨hi,ho⟩ := mem_filter.mp (mem_erase.mp hs).2
  obtain ⟨hl,hu⟩ := mem_Icc.mp hi
  obtain ⟨m,hm⟩ := h
  refine ⟨m,mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,?_⟩,hm⟩
  intro hd
  exact ho (hm ▸ hd.trans (dvd_mul_left _ _))

theorem prime_cover (N : ℕ) :
    (∑ p ∈ primes N, v p) ≤
      ∑ m ∈ odds (N/2), ∑ k ∈ range (10+2*N), c m k := by
  rw [← sum_product']
  refine cover _ _ (fun a : ℕ × ℕ => 2^(a.2+1)*a.1 + 1)
    (fun a => c a.1 a.2) (fun a => cz _ _) ?_
  intro p hp
  obtain ⟨hi, hprime, hgt⟩ := mem_filter.mp hp
  have hu := (mem_Icc.mp hi).2
  obtain ⟨x,he⟩ := hprime.odd_of_ne_two (by omega)
  obtain ⟨k,m,hm,he'⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (show x ≠ 0 by omega) 2 (by decide)
  have hxp : 0 < x := by omega
  have hmle : m ≤ x := Nat.le_of_dvd hxp (by rw [he']; exact dvd_mul_left _ _)
  have hkle : 2^k ≤ x := Nat.le_of_dvd hxp ⟨m,he'⟩
  have hk : k < 2^k := Nat.lt_two_pow_self
  have hpm : 1 ≤ m := by omega
  have eq : p = 2^(k+1)*m+1 := by rw [he, he', pow_succ', mul_assoc]
  refine ⟨(m,k),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hpm,by omega⟩,hm⟩,mem_range.mpr (by omega)⟩,eq,?_⟩
  rw [eq] at hprime ⊢
  exact (c_eq hpm hprime).le

theorem prime_bound {N : ℕ} (hM : V (N/2) ≤ (7:ℝ)/6) :
    (∑ p ∈ primes N, v p) ≤ (1:ℝ)/7 := by
  let M := N/2
  apply (prime_cover N).trans
  by_cases hzero : M = 0
  · have hz : N/2 = 0 := hzero
    simp [hz, odds]
  have h1 : 1 ∈ odds M := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
  have he : (∑ m ∈ (odds M).erase 1, v m) ≤ (1:ℝ)/6 := by
    have ha := add_sum_erase _ v h1
    rw [v_one] at ha
    change V M ≤ (7:ℝ)/6 at hM
    unfold V at hM
    linarith
  have h3 : (∑ n ∈ ((odds M).erase 1).filter (fun n => 3 ∣ n), v n) ≤ (1:ℝ)/4000 := by
    refine (three_mass M).trans ?_
    exact (mul_le_mul v_three.le hM (sum_nonneg fun i _ => vz i) (by norm_num)).trans (by norm_num)
  have hrows : (∑ m ∈ (odds M).erase 1, ∑ k ∈ range (10+2*N), c m k) ≤
      (3:ℝ)/4 * (∑ m ∈ (odds M).erase 1, v m) +
      2 * (∑ m ∈ ((odds M).erase 1).filter (fun m => 3 ∣ m), v m) := by
    rw [sum_filter, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum ?_
    intro m hm
    obtain ⟨hne,ho⟩ := mem_erase.mp hm
    have hpos := (mem_Icc.mp (mem_filter.mp ho).1).1
    by_cases hd : 3 ∣ m
    · rw [if_pos hd]
      exact (full_row hpos _).trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (vz _)))
    · rw [if_neg hd,mul_zero,add_zero,show 10+2*N = 2*(5+N) by omega]
      exact good_row (by omega) hd _
  change (∑ m ∈ odds M, ∑ k ∈ range (10+2*N), c m k) ≤ _
  rw [← add_sum_erase _ _ h1]
  linarith only [one_row (2*N),he,h3,hrows]


theorem odd_factorization (N : ℕ) :
    (∑ n ∈ (odds N).erase 1, v n) ≤
       (∑ p ∈ primes N, v p) * V (N/2) := by
  unfold V
  rw [sum_mul]
  simp only [mul_sum]
  rw [← sum_product']
  refine cover _ _ (fun a : ℕ × ℕ => a.1 * a.2)
    (fun a => v a.1 * v a.2) (fun a => mul_nonneg (vz _) (vz _)) ?_
  intro n hn
  obtain ⟨hne, hm⟩ := mem_erase.mp hn
  obtain ⟨hi,ho⟩ := mem_filter.mp hm
  obtain ⟨hpos,hmax⟩ := mem_Icc.mp hi
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne
  have hp2 := hp.two_le
  have hpne : p ≠ 2 := fun he => ho (he ▸ hd)
  have hpn := Nat.le_of_dvd hpos hd
  obtain ⟨k,he⟩ := hd
  have hkle : 2*k ≤ n := he ▸ Nat.mul_le_mul_right k hp2
  have hkpos : 1 ≤ k := by
    by_contra! hk
    have hz : k = 0 := by omega
    rw [hz,mul_zero] at he
    omega
  have hko : ¬ 2 ∣ k := fun h => ho (he ▸ h.trans (dvd_mul_left _ _))
  refine ⟨(p,k),mem_product.mpr ⟨mem_filter.mpr
    ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hp,by omega⟩,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨hkpos,by omega⟩,hko⟩⟩,he,?_⟩
  rw [he]
  exact (v_mul p k).le

theorem odd_bound (N : ℕ) : V N ≤ (7:ℝ)/6 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hz : N = 0
    · norm_num [hz,V,odds]
    have h1 : 1 ∈ odds N := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,by decide⟩
    have hh := ih (N/2) (by omega)
    have hb : (∑ n ∈ (odds N).erase 1, v n) ≤ (1:ℝ)/7 * (7/6) :=
      (odd_factorization N).trans
        (mul_le_mul (prime_bound hh) hh (sum_nonneg fun i _ => vz i) (by norm_num))
    unfold V
    rw [← add_sum_erase _ _ h1,v_one]
    linarith

theorem total_bound (N : ℕ) : (∑ n ∈ Icc 1 N, v n) ≤ (112:ℝ)/45 := by
  have he : (∑ n ∈ (Icc 1 N).filter (fun n => 2 ∣ n), v n) ≤
      v 2 * ∑ n ∈ Icc 1 N, v n := by
    refine by_factor _ _ 2 ?_
    intro n hn
    obtain ⟨hi,hd⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hi
    obtain ⟨k,he⟩ := hd
    exact ⟨k,mem_Icc.mpr ⟨by omega,by omega⟩,he⟩
  rw [v_two, t] at he
  have ho := odd_bound N
  unfold V odds at ho
  have hsplit := sum_filter_add_sum_filter_not (Icc 1 N) (fun n => 2 ∣ n) v
  linarith only [hsplit,he,ho]

end High

/-- The complementary summable weight for large values of totient height. -/
theorem upper_bound (N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, ((17:ℝ)*2^31)^(Erdos408.F n)/(n:ℝ)^36) ≤ 112 / 45 :=
  High.total_bound N

end BB

#print axioms BB.upper_bound
