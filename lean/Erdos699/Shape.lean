import Mathlib

/-!
# Erdős Problem #699, index 3: the shape of a counterexample

A counterexample at index 3 is a row `N` and a column `4 ≤ j ≤ N/2` such that no prime `p ≥ 3`
divides both `C(N,3)` and `C(N,j)`. We prove:

* `gcd_bound`: `16 (N-1)^3 ≤ 27 · gcd(C(N,3), C(N,j))^4` whenever `4 ≤ j` and `2j ≤ N`.
  The proof uses Bergman's products `Q_h = C(N,j)·C(j,3-h)·C(N-j,h)` and a fourfold combination.
* `shape`: in a counterexample, one of `N, N-1, N-2` is divisible by `2^e` with
  `16 (N-1)^3 ≤ 27 · 2^(4e)`. This reduces index 3, below any bound, to a finite list of rows.
-/

namespace Erdos699

/-- The fourfold combination of Bergman's products. -/
def comb4 {α : Type*} [CommRing α] (a b c d : α) : α :=
  -54*a^2*b*d + 36*a^2*c^2 + 54*a^2*c*d - 27*a^2*d^2 - 6*a*b^2*c - 27*a*b^2*d + 9*a*b*c*d
    - 4*a*c^3 + b^3*c + 2*b^3*d

lemma comb4_hom {α : Type*} [CommRing α] (t a b c d : α) :
    comb4 (t*a) (t*b) (t*c) (t*d) = t^4 * comb4 a b c d := by
  unfold comb4; ring

lemma comb4_cast (a b c d : ℤ) : ((comb4 a b c d : ℤ) : ℚ) = comb4 (a:ℚ) b c d := by
  unfold comb4; push_cast; ring

lemma cast_choose_three (n : ℕ) : ((n.choose 3 : ℕ) : ℚ) = n * (n - 1) * (n - 2) / 6 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (n + 1).choose 3 = n.choose 2 + n.choose 3 := Nat.choose_succ_succ' n 2
    rw [h, Nat.cast_add, ih, Nat.cast_choose_two ℚ]
    push_cast; ring

/-- `C(N,3)` divides Bergman's product `Q_h`. -/
lemma choose_three_dvd (N j h : ℕ) (hh : h ≤ 3) (hj : 3 ≤ j) (hjN : j + 3 ≤ N) :
    N.choose 3 ∣ N.choose j * (j.choose (3 - h) * (N - j).choose h) := by
  have e1 : N.choose (N - j) * (N - j).choose h = N.choose h * (N - h).choose (N - j - h) :=
    Nat.choose_mul (by omega)
  have e2 : (N - h).choose (N - j - h) = (N - h).choose j := by
    rw [← Nat.choose_symm (by omega : N - j - h ≤ N - h)]; congr 1; omega
  have e3 : (N - h).choose j * j.choose (3 - h)
      = (N - h).choose (3 - h) * (N - h - (3 - h)).choose (j - (3 - h)) :=
    Nat.choose_mul (by omega)
  have e4 : N.choose 3 * (3 : ℕ).choose h = N.choose h * (N - h).choose (3 - h) :=
    Nat.choose_mul hh
  have hs : N.choose j = N.choose (N - j) := (Nat.choose_symm (by omega)).symm
  refine ⟨(3 : ℕ).choose h * (N - h - (3 - h)).choose (j - (3 - h)), ?_⟩
  calc N.choose j * (j.choose (3 - h) * (N - j).choose h)
      = (N.choose (N - j) * (N - j).choose h) * j.choose (3 - h) := by rw [hs]; ring
    _ = N.choose h * ((N - h).choose j * j.choose (3 - h)) := by rw [e1, e2]; ring
    _ = (N.choose h * (N - h).choose (3 - h)) * (N - h - (3 - h)).choose (j - (3 - h)) := by
        rw [e3]; ring
    _ = N.choose 3 * ((3 : ℕ).choose h * (N - h - (3 - h)).choose (j - (3 - h))) := by
        rw [← e4]; ring

/-- Bergman's products for index 3 (without the common factor `C(N,j)`). -/
def P (N j h : ℕ) : ℕ := j.choose (3 - h) * (N - j).choose h

/-- `lcm(C(N,3), C(N,j))^4` divides `C(N,j)^4 · comb4(P_0, P_1, P_2, P_3)`. -/
lemma lcm_pow_dvd (N j : ℕ) (hj : 4 ≤ j) (hjN : 2 * j ≤ N) :
    ((Nat.lcm (N.choose 3) (N.choose j) : ℕ) : ℤ) ^ 4 ∣
      ((N.choose j : ℕ) : ℤ) ^ 4 * comb4 (P N j 0 : ℤ) (P N j 1) (P N j 2) (P N j 3) := by
  have hd : ∀ h ≤ 3, Nat.lcm (N.choose 3) (N.choose j) ∣ N.choose j * P N j h := fun h hh =>
    Nat.lcm_dvd (choose_three_dvd N j h hh (by omega) (by omega)) (dvd_mul_right _ _)
  obtain ⟨r0, h0⟩ := hd 0 (by norm_num)
  obtain ⟨r1, h1⟩ := hd 1 (by norm_num)
  obtain ⟨r2, h2⟩ := hd 2 (by norm_num)
  obtain ⟨r3, h3⟩ := hd 3 (by norm_num)
  refine ⟨comb4 (r0 : ℤ) r1 r2 r3, ?_⟩
  rw [← comb4_hom, ← comb4_hom]
  have c0 : ((N.choose j : ℕ) : ℤ) * (P N j 0 : ℤ) = ((Nat.lcm (N.choose 3) (N.choose j) : ℕ) : ℤ) * r0 := by
    exact_mod_cast h0
  have c1 : ((N.choose j : ℕ) : ℤ) * (P N j 1 : ℤ) = ((Nat.lcm (N.choose 3) (N.choose j) : ℕ) : ℤ) * r1 := by
    exact_mod_cast h1
  have c2 : ((N.choose j : ℕ) : ℤ) * (P N j 2 : ℤ) = ((Nat.lcm (N.choose 3) (N.choose j) : ℕ) : ℤ) * r2 := by
    exact_mod_cast h2
  have c3 : ((N.choose j : ℕ) : ℤ) * (P N j 3 : ℤ) = ((Nat.lcm (N.choose 3) (N.choose j) : ℕ) : ℤ) * r3 := by
    exact_mod_cast h3
  rw [c0, c1, c2, c3]

/-- Closed form of the combination. -/
lemma comb4_P (N j : ℕ) (hjN : j ≤ N) :
    ((comb4 (P N j 0 : ℤ) (P N j 1) (P N j 2) (P N j 3) : ℤ) : ℚ) =
      (j:ℚ)^2 * ((N:ℚ) - j)^2 * ((j:ℚ) - 1) * ((N:ℚ) - j - 1) * ((N:ℚ) - 2)^2 * ((N:ℚ) - 1) / 12 := by
  have hy : (((N - j : ℕ)) : ℚ) = (N:ℚ) - j := by rw [Nat.cast_sub hjN]
  rw [comb4_cast]
  simp only [P, Nat.sub_zero, Nat.sub_self, show (3:ℕ) - 1 = 2 from rfl, show (3:ℕ) - 2 = 1 from rfl,
    show (3:ℕ) - 3 = 0 from rfl, Nat.choose_zero_right, Nat.choose_one_right]
  push_cast
  rw [cast_choose_three, cast_choose_three, Nat.cast_choose_two ℚ, Nat.cast_choose_two ℚ, hy]
  unfold comb4
  ring

/-- The real-number estimate behind `gcd_bound`. -/
lemma final_estimate (n x G : ℚ) (hn : 8 ≤ n) (hx : 4 ≤ x) (hxn : 2 * x ≤ n) (hG : 0 ≤ G)
    (h : (n * (n - 1) * (n - 2) / 6) ^ 4 ≤
      G * (x^2 * (n - x)^2 * (x - 1) * (n - x - 1) * (n - 2)^2 * (n - 1) / 12)) :
    16 * (n - 1) ^ 3 ≤ 27 * G := by
  set y := n - x with hy
  have hxy : x * y ≤ n^2 / 4 := by nlinarith [sq_nonneg (x - y)]
  have hxy1 : (x - 1) * (y - 1) ≤ (n - 2)^2 / 4 := by nlinarith [sq_nonneg (x - y)]
  have hx0 : 0 ≤ x * y := by nlinarith
  have hx1 : 0 ≤ (x - 1) * (y - 1) := by nlinarith
  have hU : (x * y)^2 * ((x - 1) * (y - 1)) ≤ (n^2/4)^2 * ((n - 2)^2 / 4) :=
    mul_le_mul (pow_le_pow_left₀ hx0 hxy 2) hxy1 hx1 (by positivity)
  have hW : 0 ≤ (n - 2)^2 * (n - 1) / 12 := by
    have : 0 ≤ n - 1 := by linarith
    positivity
  have h2 : G * ((x * y)^2 * ((x - 1) * (y - 1)) * ((n - 2)^2 * (n - 1) / 12))
      ≤ G * ((n^2/4)^2 * ((n - 2)^2 / 4) * ((n - 2)^2 * (n - 1) / 12)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hU hW) hG
  set K := n^4 * (n - 2)^4 * (n - 1) with hK
  have hKpos : 0 < K := by
    have : 0 < n - 2 := by linarith
    have : 0 < n - 1 := by linarith
    have : 0 < n := by linarith
    positivity
  have hl : (n * (n - 1) * (n - 2) / 6) ^ 4 = K * ((n - 1)^3 / 1296) := by rw [hK]; ring
  have hr1 : G * (x^2 * (n - x)^2 * (x - 1) * (n - x - 1) * (n - 2)^2 * (n - 1) / 12)
      = G * ((x * y)^2 * ((x - 1) * (y - 1)) * ((n - 2)^2 * (n - 1) / 12)) := by rw [hy]; ring
  have hr2 : G * ((n^2/4)^2 * ((n - 2)^2 / 4) * ((n - 2)^2 * (n - 1) / 12)) = K * (G / 768) := by
    rw [hK]; ring
  have hfin : K * ((n - 1)^3 / 1296) ≤ K * (G / 768) := by
    rw [← hl, ← hr2]; exact h.trans (hr1 ▸ h2)
  have := le_of_mul_le_mul_left hfin hKpos
  linarith

theorem gcd_bound (N j : ℕ) (hj : 4 ≤ j) (hjN : 2 * j ≤ N) :
    16 * (N - 1) ^ 3 ≤ 27 * (Nat.gcd (N.choose 3) (N.choose j)) ^ 4 := by
  obtain ⟨A, hA⟩ : ∃ A, A = N.choose 3 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = N.choose j := ⟨_, rfl⟩
  have hBpos : 0 < B := hB ▸ Nat.choose_pos (by omega)
  have hgL : Nat.gcd A B * Nat.lcm A B = A * B := Nat.gcd_mul_lcm A B
  have hdvd := lcm_pow_dvd N j hj hjN
  rw [← hA, ← hB] at hdvd
  set R : ℤ := comb4 (P N j 0 : ℤ) (P N j 1) (P N j 2) (P N j 3) with hR
  have hRq := comb4_P N j (by omega)
  rw [← hR] at hRq
  have hRpos : 0 < R := by
    have h4j : (4:ℚ) ≤ j := by exact_mod_cast hj
    have hNj : (2:ℚ) * j ≤ N := by exact_mod_cast hjN
    have : (0:ℚ) < (R : ℚ) := by
      rw [hRq]
      have a3 : (0:ℚ) < (j:ℚ) - 1 := by linarith
      have a4 : (0:ℚ) < (N:ℚ) - j - 1 := by linarith
      have a6 : (0:ℚ) < (N:ℚ) - 1 := by linarith
      have a7 : (0:ℚ) < (N:ℚ) - 2 := by linarith
      have a8 : (0:ℚ) < (N:ℚ) - j := by linarith
      have a9 : (0:ℚ) < (j:ℚ) := by linarith
      positivity
    exact_mod_cast this
  have hLle : ((Nat.lcm A B : ℕ) : ℤ) ^ 4 ≤ (B : ℤ) ^ 4 * R :=
    Int.le_of_dvd (by positivity) hdvd
  have hgl : ((Nat.gcd A B : ℕ) : ℤ) ^ 4 * ((Nat.lcm A B : ℕ) : ℤ) ^ 4 = (A : ℤ) ^ 4 * (B : ℤ) ^ 4 := by
    rw [← mul_pow, ← mul_pow]; exact_mod_cast congrArg (· ^ 4) hgL
  have hg4 : (0:ℤ) ≤ ((Nat.gcd A B : ℕ) : ℤ) ^ 4 := by positivity
  have h1 := mul_le_mul_of_nonneg_left hLle hg4
  rw [hgl] at h1
  have hB4 : (0:ℤ) < (B:ℤ) ^ 4 := by positivity
  have hAle : (A:ℤ) ^ 4 ≤ ((Nat.gcd A B : ℕ) : ℤ) ^ 4 * R := by
    have h1' : (A:ℤ) ^ 4 * (B:ℤ) ^ 4 ≤ (((Nat.gcd A B : ℕ) : ℤ) ^ 4 * R) * (B:ℤ) ^ 4 := by
      calc (A:ℤ) ^ 4 * (B:ℤ) ^ 4 ≤ ((Nat.gcd A B : ℕ) : ℤ) ^ 4 * ((B:ℤ) ^ 4 * R) := h1
        _ = (((Nat.gcd A B : ℕ) : ℤ) ^ 4 * R) * (B:ℤ) ^ 4 := by ring
    exact le_of_mul_le_mul_right h1' hB4
  have hAq : ((A:ℕ):ℚ) = (N:ℚ) * ((N:ℚ) - 1) * ((N:ℚ) - 2) / 6 := by rw [hA]; exact cast_choose_three N
  have hq : ((A:ℕ):ℚ) ^ 4 ≤ ((Nat.gcd A B : ℕ) : ℚ) ^ 4 * ((R:ℤ):ℚ) := by exact_mod_cast hAle
  rw [hAq, hRq] at hq
  have hfin := final_estimate (N:ℚ) (j:ℚ) (((Nat.gcd A B : ℕ) : ℚ) ^ 4)
    (by exact_mod_cast (show 8 ≤ N by omega)) (by exact_mod_cast hj) (by exact_mod_cast hjN)
    (by positivity) hq
  have hN1 : (((N - 1 : ℕ)) : ℚ) = (N:ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have : ((16 * (N - 1) ^ 3 : ℕ) : ℚ) ≤ ((27 * (Nat.gcd A B) ^ 4 : ℕ) : ℚ) := by
    push_cast; rw [hN1]; exact hfin
  rw [hA, hB] at this
  exact_mod_cast this

/-- If `2^(k+1)` divides `N(N-1)(N-2)`, then `2^k` divides one of `N, N-1, N-2`. -/
lemma two_pow_dvd_one (N k : ℕ) (hN : 2 ≤ N) (h : 2 ^ (k + 1) ∣ N * (N - 1) * (N - 2)) :
    2 ^ k ∣ N ∨ 2 ^ k ∣ N - 1 ∨ 2 ^ k ∣ N - 2 := by
  rcases Nat.even_or_odd N with ⟨a, ha⟩ | hod
  · have hodd : Odd (N - 1) := ⟨a - 1, by omega⟩
    have hc : Nat.Coprime (2 ^ (k + 1)) (N - 1) :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hodd)
    have h' : 2 ^ (k + 1) ∣ N * (N - 2) := by
      have e : N * (N - 1) * (N - 2) = (N - 1) * (N * (N - 2)) := by ring
      rw [e] at h; exact hc.dvd_of_dvd_mul_left h
    rcases k with _ | k
    · left; simp
    · have e : N * (N - 2) = 2 ^ 2 * (a * (a - 1)) := by
        have h1 : N - 2 = 2 * (a - 1) := by omega
        have h2 : N = 2 * a := by omega
        rw [h1, h2]; ring
      have h'' : 2 ^ k ∣ a * (a - 1) := by
        rw [e, show k + 1 + 1 = 2 + k by ring, pow_add] at h'
        exact (Nat.mul_dvd_mul_iff_left (by positivity)).mp h'
      rcases Nat.even_or_odd a with ⟨b, hb⟩ | hao
      · have hodd' : Odd (a - 1) := ⟨b - 1, by omega⟩
        have hc' : Nat.Coprime (2 ^ k) (a - 1) :=
          Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hodd')
        have ha' : 2 ^ k ∣ a := hc'.dvd_of_dvd_mul_right h''
        left
        have : N = a * 2 := by omega
        rw [this, pow_succ]; exact Nat.mul_dvd_mul ha' (dvd_refl 2)
      · have hc' : Nat.Coprime (2 ^ k) a :=
          Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hao)
        have ha' : 2 ^ k ∣ a - 1 := hc'.dvd_of_dvd_mul_left h''
        right; right
        have : N - 2 = (a - 1) * 2 := by omega
        rw [this, pow_succ]; exact Nat.mul_dvd_mul ha' (dvd_refl 2)
  · have hodd2 : Odd (N - 2) := by rcases hod with ⟨a, ha⟩; exact ⟨a - 1, by omega⟩
    have hc1 : Nat.Coprime (2 ^ (k + 1)) N := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hod)
    have hc2 : Nat.Coprime (2 ^ (k + 1)) (N - 2) :=
      Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hodd2)
    have h1 : 2 ^ (k + 1) ∣ N * (N - 1) := hc2.dvd_of_dvd_mul_right h
    have h2 : 2 ^ (k + 1) ∣ N - 1 := hc1.dvd_of_dvd_mul_left h1
    right; left; exact (pow_dvd_pow 2 (Nat.le_succ k)).trans h2

lemma six_mul_choose_three (N : ℕ) : 6 * N.choose 3 = N * (N - 1) * (N - 2) := by
  have h := Nat.descFactorial_eq_factorial_mul_choose N 3
  have hd : N.descFactorial 3 = N * (N - 1) * (N - 2) := by
    simp [Nat.descFactorial_succ]; ring
  rw [hd] at h; simpa [Nat.factorial] using h.symm

/-- **Shape of an index-3 counterexample.** If no prime `p ≥ 3` divides both `C(N,3)` and `C(N,j)`
(with `4 ≤ j ≤ N/2`), then some `2^e` with `16 (N-1)^3 ≤ 27·2^(4e)` divides `N`, `N-1` or `N-2`. -/
theorem shape (N j : ℕ) (hj : 4 ≤ j) (hjN : 2 * j ≤ N)
    (hce : ∀ p, p.Prime → 3 ≤ p → p ∣ N.choose 3 → ¬ p ∣ N.choose j) :
    ∃ e, (2 ^ e ∣ N ∨ 2 ^ e ∣ N - 1 ∨ 2 ^ e ∣ N - 2) ∧ 16 * (N - 1) ^ 3 ≤ 27 * (2 ^ e) ^ 4 := by
  rcases Nat.eq_two_pow_or_exists_odd_prime_and_dvd (Nat.gcd (N.choose 3) (N.choose j)) with
    ⟨k, hk⟩ | ⟨p, hp, hpg, hpo⟩
  · refine ⟨k, ?_, ?_⟩
    · apply two_pow_dvd_one N k (by omega)
      have h1 : 2 ^ k ∣ N.choose 3 := hk ▸ Nat.gcd_dvd_left _ _
      rw [← six_mul_choose_three, pow_succ, show (6:ℕ) = 2 * 3 by rfl]
      calc 2 ^ k * 2 ∣ N.choose 3 * 2 := Nat.mul_dvd_mul h1 (dvd_refl 2)
        _ ∣ 2 * 3 * N.choose 3 := ⟨3, by ring⟩
    · rw [← hk]; exact gcd_bound N j hj hjN
  · exfalso
    have hp3 : 3 ≤ p := by
      rcases hp.eq_two_or_odd' with h2 | _
      · subst h2; exact absurd hpo (by decide)
      · have := hp.two_le
        rcases Nat.lt_or_ge p 3 with hlt | hge
        · interval_cases p; exact absurd hpo (by decide)
        · exact hge
    exact hce p hp hp3 (hpg.trans (Nat.gcd_dvd_left _ _)) (hpg.trans (Nat.gcd_dvd_right _ _))

/-- `shape`, stated against the predicate of `erdos_699` in google-deepmind/formal-conjectures
(`FormalConjectures/ErdosProblems/699.lean`) with `i = 3`. -/
theorem erdos_699_three_shape (n j : ℕ) (hj : 3 < j) (hjn : j ≤ n / 2)
    (hce : ¬ ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ p ∣ Nat.gcd (Nat.choose n 3) (Nat.choose n j)) :
    ∃ e, (2 ^ e ∣ n ∨ 2 ^ e ∣ n - 1 ∨ 2 ^ e ∣ n - 2) ∧ 16 * (n - 1) ^ 3 ≤ 27 * (2 ^ e) ^ 4 := by
  refine shape n j (by omega) (by omega) (fun p hp h3 h1 h2 => hce ⟨p, hp, h3, Nat.dvd_gcd h1 h2⟩)

end Erdos699
