import Mathlib.Tactic

namespace CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153

/-!
Bloque separado para `N_* = 25, m_G = 153` con `a = u_tilde / 4 ≠ 0` y `b = L_A / 3`:
- Incluye las identidades base del sistema acoplado
  `g^2 = F^2 + 16*a^2`, `b^2 = F^2 - 34*a^2`, `K_A^2 = 16*F^2 + 306*a^2`
  y la cota `34 * a^2 ≤ F^2`.
- Formaliza las obstrucciones locales exactas (`8 ∣ a`, `4 ∣ K_A`, `3 ∣ a`, `5 ∣ a`, `7 ∣ a`).
- Formaliza el **descenso infinito elemental de Fermat** completo sobre la cuártica
  `b^2 = v^4 - 42 * u^2 * v^2 + 16 * u^4`, cerrando **incondicionalmente para todo `F : ℤ`**
  la existencia de soluciones enteras con `a ≠ 0` de `(g^2 = F^2 + 16*a^2 ∧ b^2 = F^2 - 34*a^2)`
  (en particular `F = 841 = 29^2` y todo el sector `3 ∤ K_A` de `N_* = 25` para todo exponente).
- Cero `sorry` y cero `sorryAx`; se imprimen `#print axioms` al final.
-/

/-! ### 1. Identidades y cotas base del sistema acoplado -/

theorem cota_34_a_sq_le_F_sq (b F a : ℤ)
    (hb : b^2 = F^2 - 34 * a^2) :
    34 * a^2 ≤ F^2 := by
  have hb0 : 0 ≤ b^2 := sq_nonneg b
  linarith

theorem identidad_g2_mas_b2_en_153 (g b F a : ℤ)
    (hg : g^2 = F^2 + 16 * a^2)
    (hb : b^2 = F^2 - 34 * a^2) :
    g^2 + b^2 = 2 * F^2 - 18 * a^2 := by
  linarith

theorem identidad_KA2_menos_16F2_en_153 (KA F a : ℤ)
    (hKA : KA^2 = 16 * F^2 + 306 * a^2) :
    KA^2 - 16 * F^2 = 306 * a^2 := by
  linarith

/-! ### 2. Cascada 2-ádica y obstrucciones locales (módulos 3, 5 y 7) -/

private lemma int_sq_mod8_aux (x : ℤ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  interval_cases (x % 8) <;> decide

private lemma int_sq_mod8_of_odd (x : ℤ) (hx : x % 2 = 1) : x ^ 2 % 8 = 1 := by
  have hr : x = 8 * (x / 8) + x % 8 := by omega
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    have hmul : x ^ 2 = (x % 8) ^ 2 + 8 * (8 * (x / 8) ^ 2 + 2 * (x / 8) * (x % 8)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [h1]
  have h0 : 0 ≤ x % 8 := Int.emod_nonneg x (by norm_num)
  have h8 : x % 8 < 8 := Int.emod_lt_of_pos x (by norm_num)
  have hpar : (x % 8) % 2 = 1 := by omega
  interval_cases h : (x % 8) <;> omega

private lemma even_of_sq_even_int (x : ℤ) (h : x ^ 2 % 2 = 0) : (2 : ℤ) ∣ x := by
  have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by norm_num)
  have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by norm_num)
  have hsq : x ^ 2 % 2 = (x % 2) ^ 2 % 2 := by
    have hr : x = 2 * (x / 2) + x % 2 := by omega
    have hmul : x ^ 2 = (x % 2) ^ 2 + 2 * (2 * (x / 2) ^ 2 + 2 * (x / 2) * (x % 2)) := by
      conv_lhs => rw [hr]
      ring
    rw [hmul, Int.add_mul_emod_self_left]
  rw [hsq] at h
  have : x % 2 = 0 := by
    interval_cases (x % 2) <;> omega
  exact Int.dvd_of_emod_eq_zero this

theorem ocho_dvd_a_y_cuatro_dvd_KA_en_153 (b F a KA : ℤ)
    (hF_odd : F % 2 = 1)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (8 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA := by
  have hF8 : F ^ 2 % 8 = 1 := int_sq_mod8_of_odd F hF_odd
  have h2a : (2 : ℤ) ∣ a := by
    by_contra hna
    have ha_odd : a % 2 = 1 := by
      have : a % 2 ≠ 0 := fun h0 => hna (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha8 : a ^ 2 % 8 = 1 := int_sq_mod8_of_odd a ha_odd
    have hb8 : b ^ 2 % 8 = 7 := by
      have : b ^ 2 % 8 = (F ^ 2 % 8 - 34 * (a ^ 2 % 8)) % 8 := by
        rw [hb]; omega
      omega
    rcases int_sq_mod8_aux b with h0 | h1 | h4 <;> omega
  rcases h2a with ⟨a1, rfl⟩
  have h2KA : (2 : ℤ) ∣ KA := by
    apply even_of_sq_even_int
    have : KA ^ 2 = 2 * (8 * F ^ 2 + 612 * a1 ^ 2) := by linarith
    omega
  rcases h2KA with ⟨k1, rfl⟩
  have hk1_eq : k1 ^ 2 = 4 * F ^ 2 + 306 * a1 ^ 2 := by linarith
  have h2a1 : (2 : ℤ) ∣ a1 := by
    by_contra hna1
    have ha1_odd : a1 % 2 = 1 := by
      have : a1 % 2 ≠ 0 := fun h0 => hna1 (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha1_sq : a1 ^ 2 % 8 = 1 := int_sq_mod8_of_odd a1 ha1_odd
    have hk1_8 : k1 ^ 2 % 8 = 2 ∨ k1 ^ 2 % 8 = 6 := by
      have hrem : k1 ^ 2 % 8 = (4 * (F ^ 2 % 8) + 306 * (a1 ^ 2 % 8)) % 8 := by
        rw [hk1_eq]; omega
      omega
    rcases int_sq_mod8_aux k1 with h0 | h1 | h4 <;> omega
  rcases h2a1 with ⟨a2, rfl⟩
  have h2k1 : (2 : ℤ) ∣ k1 := by
    apply even_of_sq_even_int
    have : k1 ^ 2 = 2 * (2 * F ^ 2 + 612 * a2 ^ 2) := by linarith
    omega
  rcases h2k1 with ⟨k2, rfl⟩
  have hk2_eq : k2 ^ 2 = F ^ 2 + 306 * a2 ^ 2 := by linarith
  have h2a2 : (2 : ℤ) ∣ a2 := by
    by_contra hna2
    have ha2_odd : a2 % 2 = 1 := by
      have : a2 % 2 ≠ 0 := fun h0 => hna2 (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha2_sq : a2 ^ 2 % 8 = 1 := int_sq_mod8_of_odd a2 ha2_odd
    have hk2_8 : k2 ^ 2 % 8 = 3 := by
      have hrem : k2 ^ 2 % 8 = (F ^ 2 % 8 + 306 * (a2 ^ 2 % 8)) % 8 := by
        rw [hk2_eq]; omega
      omega
    rcases int_sq_mod8_aux k2 with h0 | h1 | h4 <;> omega
  rcases h2a2 with ⟨a3, rfl⟩
  exact ⟨⟨a3, by ring⟩, ⟨k2, by ring⟩⟩

theorem tres_dvd_a_en_153 (g F a : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg3 : ¬ (3 : ℤ) ∣ g)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2) :
    (3 : ℤ) ∣ a := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hg
  push_cast at hm
  have hF0 : (F : ZMod 3) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp h)
  have hg0 : (g : ZMod 3) ≠ 0 := fun h => hg3 ((ZMod.intCast_zmod_eq_zero_iff_dvd g 3).mp h)
  have aux : ∀ x y z : ZMod 3, y ≠ 0 → x ≠ 0 → x ^ 2 = y ^ 2 + 16 * z ^ 2 → z = 0 := by decide
  have ha0 : (a : ZMod 3) = 0 := aux (g : ZMod 3) (F : ZMod 3) (a : ZMod 3) hF0 hg0 hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0

theorem cinco_dvd_a_en_153 (g F a : ℤ)
    (hF : ¬ (5 : ℤ) ∣ F)
    (hg5 : ¬ (5 : ℤ) ∣ g)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2) :
    (5 : ℤ) ∣ a := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 5)) hg
  push_cast at hm
  have hF0 : (F : ZMod 5) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 5).mp h)
  have hg0 : (g : ZMod 5) ≠ 0 := fun h => hg5 ((ZMod.intCast_zmod_eq_zero_iff_dvd g 5).mp h)
  have aux : ∀ x y z : ZMod 5, y ≠ 0 → x ≠ 0 → x ^ 2 = y ^ 2 + 16 * z ^ 2 → z = 0 := by decide
  have ha0 : (a : ZMod 5) = 0 := aux (g : ZMod 5) (F : ZMod 5) (a : ZMod 5) hF0 hg0 hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 5).mp ha0

theorem siete_dvd_a_en_153 (g b KA F a : ℤ)
    (hF : ¬ (7 : ℤ) ∣ F)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (7 : ℤ) ∣ a := by
  have hm1 := congrArg (fun z : ℤ => (z : ZMod 7)) hg
  have hm2 := congrArg (fun z : ℤ => (z : ZMod 7)) hb
  have hm3 := congrArg (fun z : ℤ => (z : ZMod 7)) hKA
  push_cast at hm1 hm2 hm3
  have hF0 : (F : ZMod 7) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 7).mp h)
  have aux : ∀ g0 b0 k0 F0 a0 : ZMod 7,
      F0 ≠ 0 →
      g0 ^ 2 = F0 ^ 2 + 16 * a0 ^ 2 →
      b0 ^ 2 = F0 ^ 2 - 34 * a0 ^ 2 →
      k0 ^ 2 = 16 * F0 ^ 2 + 306 * a0 ^ 2 →
      a0 = 0 := by decide
  have ha0 : (a : ZMod 7) = 0 :=
    aux (g : ZMod 7) (b : ZMod 7) (KA : ZMod 7) (F : ZMod 7) (a : ZMod 7) hF0 hm1 hm2 hm3
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 7).mp ha0

/-! ### 3. Lemas elementales en `ℕ` para el descenso infinito de Fermat -/

private lemma nat_eq_of_sq_eq_sq {a b : ℕ} (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith

private lemma nat_odd_of_sq_odd {n : ℕ} (h : n ^ 2 % 2 = 1) : n % 2 = 1 := by
  by_contra hne
  have h0 : n % 2 = 0 := by omega
  have : n ^ 2 % 2 = 0 := by rw [Nat.pow_mod, h0]
  omega

private lemma nat_coprime_mul_eq_sq_left :
    ∀ m : ℕ, ∀ n k : ℕ, Nat.Coprime m n → m * n = k ^ 2 → ∃ a : ℕ, m = a ^ 2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro n k hcop hmul
    by_cases hm0 : m = 0
    · exact ⟨0, by simp [hm0]⟩
    by_cases hm1 : m = 1
    · exact ⟨1, by simp [hm1]⟩
    have hm2 : 2 ≤ m := by omega
    obtain ⟨p, hp_prime, hp_dvd_m⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    have hp_dvd_k2 : p ∣ k ^ 2 := by
      rw [← hmul]
      exact dvd_mul_of_dvd_left hp_dvd_m n
    have hp_dvd_k : p ∣ k := hp_prime.dvd_of_dvd_pow hp_dvd_k2
    obtain ⟨k', rfl⟩ := hp_dvd_k
    have hp2_dvd_mn : p ^ 2 ∣ m * n := by
      rw [hmul]
      exact ⟨k' ^ 2, by ring⟩
    have hp_cop_n : Nat.Coprime p n := hcop.coprime_dvd_left hp_dvd_m
    have hp2_cop_n : Nat.Coprime (p ^ 2) n := hp_cop_n.pow_left 2
    have hp2_dvd_m : p ^ 2 ∣ m := hp2_cop_n.dvd_of_dvd_mul_right hp2_dvd_mn
    obtain ⟨m', rfl⟩ := hp2_dvd_m
    have hp_pos : 0 < p := hp_prime.pos
    have hp2_pos : 0 < p ^ 2 := by positivity
    have hm'_pos : 0 < m' := by
      by_contra h0
      have : m' = 0 := by omega
      subst this; simp at hm0
    have hm'_lt : m' < p ^ 2 * m' := by
      have hp2_ge4 : 4 ≤ p ^ 2 := by
        have := hp_prime.two_le
        nlinarith
      nlinarith
    have hcop' : Nat.Coprime m' n := hcop.coprime_dvd_left ⟨p ^ 2, by ring⟩
    have hmul' : m' * n = k' ^ 2 := by
      have h1 : p ^ 2 * (m' * n) = p ^ 2 * (k' ^ 2) := by
        calc
          p ^ 2 * (m' * n) = (p ^ 2 * m') * n := by ring
          _ = (p * k') ^ 2 := hmul
          _ = p ^ 2 * k' ^ 2 := by ring
      exact Nat.eq_of_mul_eq_mul_left hp2_pos h1
    obtain ⟨a', ha'⟩ := ih m' hm'_lt n k' hcop' hmul'
    exact ⟨p * a', by rw [ha']; ring⟩

private lemma nat_coprime_mul_eq_sq (m n k : ℕ)
    (hcop : Nat.Coprime m n) (hmul : m * n = k ^ 2) :
    (∃ a : ℕ, m = a ^ 2) ∧ (∃ b : ℕ, n = b ^ 2) := by
  refine ⟨nat_coprime_mul_eq_sq_left m n k hcop hmul,
          nat_coprime_mul_eq_sq_left n m k hcop.symm (by rw [mul_comm]; exact hmul)⟩

private lemma nat_coprime_mul_eq_prime_mul_sq (p m n k : ℕ)
    (hp : Nat.Prime p) (hcop : Nat.Coprime m n) (hmul : m * n = p * k ^ 2) :
    ∃ A B : ℕ, Nat.Coprime A B ∧ A * B = k ∧
      ((m = A ^ 2 ∧ n = p * B ^ 2) ∨ (m = p * B ^ 2 ∧ n = A ^ 2)) := by
  have hpdvd : p ∣ m * n := ⟨k ^ 2, hmul⟩
  rcases hp.dvd_mul.mp hpdvd with ⟨m1, rfl⟩ | ⟨n1, rfl⟩
  · have hcop1 : Nat.Coprime m1 n := hcop.coprime_dvd_left ⟨p, by ring⟩
    have hmul1 : m1 * n = k ^ 2 := by
      have : p * (m1 * n) = p * k ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    obtain ⟨⟨B, hB⟩, ⟨A, hA⟩⟩ := nat_coprime_mul_eq_sq m1 n k hcop1 hmul1
    have hcopAB : Nat.Coprime A B := by
      have h1 : Nat.Coprime (A ^ 2) (B ^ 2) := by rw [← hA, ← hB]; exact hcop1.symm
      exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) A (B ^ 2)).mp h1 |>
        fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) A B).mp h2
    have hABk : A * B = k := by
      have hsq : (A * B) ^ 2 = k ^ 2 := by
        calc (A * B) ^ 2 = B ^ 2 * A ^ 2 := by ring
        _ = m1 * n := by rw [← hB, ← hA]
        _ = k ^ 2 := hmul1
      exact nat_eq_of_sq_eq_sq hsq
    exact ⟨A, B, hcopAB, hABk, Or.inr ⟨by rw [hB], hA⟩⟩
  · have hcop1 : Nat.Coprime m n1 := hcop.coprime_dvd_right ⟨p, by ring⟩
    have hmul1 : m * n1 = k ^ 2 := by
      have : p * (m * n1) = p * k ^ 2 := by linarith
      exact Nat.eq_of_mul_eq_mul_left hp.pos this
    obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := nat_coprime_mul_eq_sq m n1 k hcop1 hmul1
    have hcopAB : Nat.Coprime A B := by
      have h1 : Nat.Coprime (A ^ 2) (B ^ 2) := by rw [← hA, ← hB]; exact hcop1
      exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) A (B ^ 2)).mp h1 |>
        fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) A B).mp h2
    have hABk : A * B = k := by
      have hsq : (A * B) ^ 2 = k ^ 2 := by
        calc (A * B) ^ 2 = A ^ 2 * B ^ 2 := by ring
        _ = m * n1 := by rw [← hA, ← hB]
        _ = k ^ 2 := hmul1
      exact nat_eq_of_sq_eq_sq hsq
    exact ⟨A, B, hcopAB, hABk, Or.inl ⟨hA, by rw [hB]⟩⟩

private lemma nat_coprime_mul_eq_10_mul_sq (A B w : ℕ)
    (hcop : Nat.Coprime A B) (hmul : A * B = 10 * w ^ 2) :
    ∃ X Y : ℕ, Nat.Coprime X Y ∧ X * Y = w ∧
      ( (A = X ^ 2 ∧ B = 10 * Y ^ 2 ∧ X % 2 = 1 ∧ ¬ (5 ∣ X)) ∨
        (A = 2 * X ^ 2 ∧ B = 5 * Y ^ 2 ∧ Y % 2 = 1 ∧ ¬ (5 ∣ X)) ∨
        (A = 5 * X ^ 2 ∧ B = 2 * Y ^ 2 ∧ X % 2 = 1 ∧ ¬ (5 ∣ Y)) ∨
        (A = 10 * X ^ 2 ∧ B = Y ^ 2 ∧ Y % 2 = 1 ∧ ¬ (5 ∣ Y)) ) := by
  have h2dvd : 2 ∣ A * B := ⟨5 * w ^ 2, by linarith⟩
  have h5dvd : 5 ∣ A * B := ⟨2 * w ^ 2, by linarith⟩
  have h2p : Nat.Prime 2 := by norm_num
  have h5p : Nat.Prime 5 := by norm_num
  rcases h2p.dvd_mul.mp h2dvd with ⟨A1, hA1⟩ | ⟨B1, hB1⟩
  · -- 2 ∣ A
    have hB_odd : B % 2 = 1 := by
      by_contra h
      have h2B : 2 ∣ B := by omega
      have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd ⟨A1, hA1⟩ h2B
      rw [hcop.gcd_eq_one] at h2g; omega
    rcases h5p.dvd_mul.mp h5dvd with ⟨A2, hA2⟩ | ⟨B2, hB2⟩
    · -- 2 ∣ A y 5 ∣ A => 10 ∣ A
      have h10A : 10 ∣ A := by
        have hcop25 : Nat.Coprime 2 5 := by norm_num
        exact hcop25.mul_dvd_of_dvd_of_dvd ⟨A1, hA1⟩ ⟨A2, hA2⟩
      obtain ⟨A0, rfl⟩ := h10A
      have h5nB : ¬ (5 ∣ B) := by
        intro h5B
        have h5g : 5 ∣ Nat.gcd (10 * A0) B := Nat.dvd_gcd ⟨2 * A0, by ring⟩ h5B
        rw [hcop.gcd_eq_one] at h5g; omega
      have hcop0 : Nat.Coprime A0 B := hcop.coprime_dvd_left ⟨10, by ring⟩
      have hmul0 : A0 * B = w ^ 2 := by
        have : 10 * (A0 * B) = 10 * w ^ 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := nat_coprime_mul_eq_sq A0 B w hcop0 hmul0
      have hcopXY : Nat.Coprime X Y := by
        have h1 : Nat.Coprime (X ^ 2) (Y ^ 2) := by rw [← hX, ← hY]; exact hcop0
        exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) X (Y ^ 2)).mp h1 |>
          fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) X Y).mp h2
      have hXYw : X * Y = w := by
        have : (X * Y) ^ 2 = w ^ 2 := by
          calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
          _ = A0 * B := by rw [← hX, ← hY]
          _ = w ^ 2 := hmul0
        exact nat_eq_of_sq_eq_sq this
      have hY_odd : Y % 2 = 1 := nat_odd_of_sq_odd (by rwa [← hY])
      have h5nY : ¬ (5 ∣ Y) := fun h5Y => h5nB (by rw [hY]; exact dvd_pow h5Y (by norm_num))
      exact ⟨X, Y, hcopXY, hXYw, Or.inr (Or.inr (Or.inr ⟨by rw [hX], hY, hY_odd, h5nY⟩))⟩
    · -- 2 ∣ A y 5 ∣ B
      subst hA1; subst hB2
      have h5nA1 : ¬ (5 ∣ A1) := by
        intro h5A
        have h5g : 5 ∣ Nat.gcd (2 * A1) (5 * B2) :=
          Nat.dvd_gcd (dvd_mul_of_dvd_right h5A 2) ⟨B2, rfl⟩
        rw [hcop.gcd_eq_one] at h5g; omega
      have hcop0 : Nat.Coprime A1 B2 :=
        (hcop.coprime_dvd_left ⟨2, by ring⟩).coprime_dvd_right ⟨5, by ring⟩
      have hmul0 : A1 * B2 = w ^ 2 := by
        have : 10 * (A1 * B2) = 10 * w ^ 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := nat_coprime_mul_eq_sq A1 B2 w hcop0 hmul0
      have hcopXY : Nat.Coprime X Y := by
        have h1 : Nat.Coprime (X ^ 2) (Y ^ 2) := by rw [← hX, ← hY]; exact hcop0
        exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) X (Y ^ 2)).mp h1 |>
          fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) X Y).mp h2
      have hXYw : X * Y = w := by
        have : (X * Y) ^ 2 = w ^ 2 := by
          calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
          _ = A1 * B2 := by rw [← hX, ← hY]
          _ = w ^ 2 := hmul0
        exact nat_eq_of_sq_eq_sq this
      have hY_odd : Y % 2 = 1 := by
        rw [hY] at hB_odd
        exact nat_odd_of_sq_odd (by omega)
      have h5nX : ¬ (5 ∣ X) := fun h5X => h5nA1 (by rw [hX]; exact dvd_pow h5X (by norm_num))
      exact ⟨X, Y, hcopXY, hXYw, Or.inr (Or.inl ⟨by rw [hX], by rw [hY], hY_odd, h5nX⟩)⟩
  · -- 2 ∣ B
    have hA_odd : A % 2 = 1 := by
      by_contra h
      have h2A : 2 ∣ A := by omega
      have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A ⟨B1, hB1⟩
      rw [hcop.gcd_eq_one] at h2g; omega
    rcases h5p.dvd_mul.mp h5dvd with ⟨A2, hA2⟩ | ⟨B2, hB2⟩
    · -- 5 ∣ A y 2 ∣ B
      subst hA2; subst hB1
      have h5nB1 : ¬ (5 ∣ B1) := by
        intro h5B
        have h5g : 5 ∣ Nat.gcd (5 * A2) (2 * B1) :=
          Nat.dvd_gcd ⟨A2, rfl⟩ (dvd_mul_of_dvd_right h5B 2)
        rw [hcop.gcd_eq_one] at h5g; omega
      have hcop0 : Nat.Coprime A2 B1 :=
        (hcop.coprime_dvd_left ⟨5, by ring⟩).coprime_dvd_right ⟨2, by ring⟩
      have hmul0 : A2 * B1 = w ^ 2 := by
        have : 10 * (A2 * B1) = 10 * w ^ 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := nat_coprime_mul_eq_sq A2 B1 w hcop0 hmul0
      have hcopXY : Nat.Coprime X Y := by
        have h1 : Nat.Coprime (X ^ 2) (Y ^ 2) := by rw [← hX, ← hY]; exact hcop0
        exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) X (Y ^ 2)).mp h1 |>
          fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) X Y).mp h2
      have hXYw : X * Y = w := by
        have : (X * Y) ^ 2 = w ^ 2 := by
          calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
          _ = A2 * B1 := by rw [← hX, ← hY]
          _ = w ^ 2 := hmul0
        exact nat_eq_of_sq_eq_sq this
      have hX_odd : X % 2 = 1 := by
        rw [hX] at hA_odd
        exact nat_odd_of_sq_odd (by omega)
      have h5nY : ¬ (5 ∣ Y) := fun h5Y => h5nB1 (by rw [hY]; exact dvd_pow h5Y (by norm_num))
      exact ⟨X, Y, hcopXY, hXYw, Or.inr (Or.inr (Or.inl ⟨by rw [hX], by rw [hY], hX_odd, h5nY⟩))⟩
    · -- 2 ∣ B y 5 ∣ B => 10 ∣ B
      have h10B : 10 ∣ B := by
        have hcop25 : Nat.Coprime 2 5 := by norm_num
        exact hcop25.mul_dvd_of_dvd_of_dvd ⟨B1, hB1⟩ ⟨B2, hB2⟩
      obtain ⟨B0, rfl⟩ := h10B
      have h5nA : ¬ (5 ∣ A) := by
        intro h5A
        have h5g : 5 ∣ Nat.gcd A (10 * B0) := Nat.dvd_gcd h5A ⟨2 * B0, by ring⟩
        rw [hcop.gcd_eq_one] at h5g; omega
      have hcop0 : Nat.Coprime A B0 := hcop.coprime_dvd_right ⟨10, by ring⟩
      have hmul0 : A * B0 = w ^ 2 := by
        have : 10 * (A * B0) = 10 * w ^ 2 := by linarith
        exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
      obtain ⟨⟨X, hX⟩, ⟨Y, hY⟩⟩ := nat_coprime_mul_eq_sq A B0 w hcop0 hmul0
      have hcopXY : Nat.Coprime X Y := by
        have h1 : Nat.Coprime (X ^ 2) (Y ^ 2) := by rw [← hX, ← hY]; exact hcop0
        exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) X (Y ^ 2)).mp h1 |>
          fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) X Y).mp h2
      have hXYw : X * Y = w := by
        have : (X * Y) ^ 2 = w ^ 2 := by
          calc (X * Y) ^ 2 = X ^ 2 * Y ^ 2 := by ring
          _ = A * B0 := by rw [← hX, ← hY]
          _ = w ^ 2 := hmul0
        exact nat_eq_of_sq_eq_sq this
      have hX_odd : X % 2 = 1 := nat_odd_of_sq_odd (by rwa [← hX])
      have h5nX : ¬ (5 ∣ X) := fun h5X => h5nA (by rw [hX]; exact dvd_pow h5X (by norm_num))
      exact ⟨X, Y, hcopXY, hXYw, Or.inl ⟨hX, by rw [hY], hX_odd, h5nX⟩⟩

/-! ### 4. Parametrización pitagórica elemental de `A^2 - B^2 = 16 * Y^2` -/

private lemma param_diff_sq_16 (A B Y : ℕ)
    (hA_odd : A % 2 = 1) (hB_odd : B % 2 = 1)
    (hcop : Nat.Coprime A B) (hY_pos : 0 < Y)
    (heq : A ^ 2 = B ^ 2 + 16 * Y ^ 2) :
    ∃ s t : ℕ, 0 < s ∧ t % 2 = 1 ∧ Nat.Coprime s t ∧ s * t = Y ∧
      A = t ^ 2 + 4 * s ^ 2 ∧
      (B : ℤ) ^ 2 = ((t : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2) ^ 2 := by
  have hB_lt_A : B < A := by nlinarith
  have hAB_even : 2 ∣ (A - B) := by omega
  have hApB_even : 2 ∣ (A + B) := by omega
  set p := (A - B) / 2
  set q := (A + B) / 2
  have hp_eq : 2 * p = A - B := by omega
  have hq_eq : 2 * q = A + B := by omega
  have hpq_sum : p + q = A := by omega
  have hpq_diff : q - p = B := by omega
  have hp_le_q : p ≤ q := by omega
  have hpq_mul : p * q = 4 * Y ^ 2 := by
    have h1 : (A - B) * (A + B) = 16 * Y ^ 2 := by
      have : (A - B) * (A + B) + B ^ 2 = A ^ 2 := by
        zify [le_of_lt hB_lt_A]; ring
      omega
    nlinarith
  have hcop_pq : Nat.Coprime p q := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd p q
    have hgp : g ∣ p := Nat.gcd_dvd_left p q
    have hgq : g ∣ q := Nat.gcd_dvd_right p q
    have hgA : g ∣ A := by rw [← hpq_sum]; exact dvd_add hgp hgq
    have hgB : g ∣ B := by rw [← hpq_diff]; exact Nat.dvd_sub hgq hgp
    have hg1 : g ∣ Nat.gcd A B := Nat.dvd_gcd hgA hgB
    rw [hcop.gcd_eq_one] at hg1
    exact Nat.dvd_one.mp hg1
  -- Como p + q = A es impar, uno de p, q es par y el otro es impar
  by_cases hp_even : p % 2 = 0
  · have hq_odd : q % 2 = 1 := by omega
    have h4p : 4 ∣ p := by
      have hcop4q : Nat.Coprime 4 q := by
        have h2q : Nat.Coprime 2 q :=
          (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr (by omega)
        exact h2q.pow_left 2
      exact hcop4q.dvd_of_dvd_mul_right ⟨Y ^ 2, hpq_mul⟩
    obtain ⟨r, hr⟩ := h4p
    have hcop_rq : Nat.Coprime r q := hcop_pq.coprime_dvd_left ⟨4, by linarith⟩
    have hmul_rq : r * q = Y ^ 2 := by
      have : 4 * (r * q) = 4 * Y ^ 2 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := nat_coprime_mul_eq_sq r q Y hcop_rq hmul_rq
    have hcop_st : Nat.Coprime s t := by
      have h1 : Nat.Coprime (s ^ 2) (t ^ 2) := by rw [← hs, ← ht]; exact hcop_rq
      exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) s (t ^ 2)).mp h1 |>
        fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) s t).mp h2
    have hstY : s * t = Y := by
      have : (s * t) ^ 2 = Y ^ 2 := by
        calc (s * t) ^ 2 = s ^ 2 * t ^ 2 := by ring
        _ = r * q := by rw [← hs, ← ht]
        _ = Y ^ 2 := hmul_rq
      exact nat_eq_of_sq_eq_sq this
    have hs_pos : 0 < s := by
      by_contra h0; have : s = 0 := by omega
      subst this; simp at hstY; omega
    have ht_odd : t % 2 = 1 := nat_odd_of_sq_odd (by rwa [← ht])
    refine ⟨s, t, hs_pos, ht_odd, hcop_st, hstY, by linarith, ?_⟩
    have hB_nat : B + 4 * s ^ 2 = t ^ 2 := by omega
    have hB_z : (B : ℤ) + 4 * (s : ℤ) ^ 2 = (t : ℤ) ^ 2 := by exact_mod_cast hB_nat
    have hB_eq : (B : ℤ) = (t : ℤ) ^ 2 - 4 * (s : ℤ) ^ 2 := by linarith
    rw [hB_eq]
  · have hp_odd : p % 2 = 1 := by omega
    have hq_even : q % 2 = 0 := by omega
    have h4q : 4 ∣ q := by
      have hcop4p : Nat.Coprime 4 p := by
        have h2p : Nat.Coprime 2 p :=
          (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 2)).mpr (by omega)
        exact h2p.pow_left 2
      exact hcop4p.dvd_of_dvd_mul_left ⟨Y ^ 2, hpq_mul⟩
    obtain ⟨r, hr⟩ := h4q
    have hcop_pr : Nat.Coprime p r := hcop_pq.coprime_dvd_right ⟨4, by linarith⟩
    have hmul_pr : p * r = Y ^ 2 := by
      have : 4 * (p * r) = 4 * Y ^ 2 := by nlinarith
      exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
    obtain ⟨⟨t, ht⟩, ⟨s, hs⟩⟩ := nat_coprime_mul_eq_sq p r Y hcop_pr hmul_pr
    have hcop_st : Nat.Coprime s t := by
      have h1 : Nat.Coprime (s ^ 2) (t ^ 2) := by rw [← hs, ← ht]; exact hcop_pr.symm
      exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) s (t ^ 2)).mp h1 |>
        fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) s t).mp h2
    have hstY : s * t = Y := by
      have : (s * t) ^ 2 = Y ^ 2 := by
        calc (s * t) ^ 2 = t ^ 2 * s ^ 2 := by ring
        _ = p * r := by rw [← ht, ← hs]
        _ = Y ^ 2 := hmul_pr
      exact nat_eq_of_sq_eq_sq this
    have hs_pos : 0 < s := by
      by_contra h0; have : s = 0 := by omega
      subst this; simp at hstY; omega
    have ht_odd : t % 2 = 1 := nat_odd_of_sq_odd (by rwa [← ht])
    refine ⟨s, t, hs_pos, ht_odd, hcop_st, hstY, by linarith, ?_⟩
    have hB_nat : B + t ^ 2 = 4 * s ^ 2 := by omega
    have hB_z : (B : ℤ) + (t : ℤ) ^ 2 = 4 * (s : ℤ) ^ 2 := by exact_mod_cast hB_nat
    have hB_eq : (B : ℤ) = 4 * (s : ℤ) ^ 2 - (t : ℤ) ^ 2 := by linarith
    rw [hB_eq]; ring

/-! ### 5. Obstrucciones mod 8 (Rama II y Rama I con `ε = -1`) y mod 5 -/

private lemma mod8_sq_of_odd_nat (n : ℕ) (hn : n % 2 = 1) : (n : ZMod 8) ^ 2 = 1 := by
  have hvz : (n : ℤ) ^ 2 % 8 = 1 := int_sq_mod8_of_odd (n : ℤ) (by omega)
  have hdiv : (8 : ℤ) ∣ (n : ℤ) ^ 2 - 1 := Int.dvd_of_emod_eq_zero (by omega)
  have hz : (((n : ℤ) ^ 2 - 1 : ℤ) : ZMod 8) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mpr hdiv
  push_cast at hz
  exact sub_eq_zero.mp hz

private lemma mod8_odd_mul2_ne_zero (n : ℕ) (hn : n % 2 = 1) : (n : ZMod 8) * 2 ≠ 0 := by
  intro h0
  have h1 : (((n : ℤ) * 2 : ℤ) : ZMod 8) = 0 := by push_cast; exact h0
  have h2 : (8 : ℤ) ∣ (n : ℤ) * 2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp h1
  omega

private lemma mod8_rama2_impossible (v X Y : ℕ) (hv : v % 2 = 1)
    (hcase :
      (X % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 + 5 * ((X : ℤ) ^ 4 + 68 * (Y : ℤ) ^ 4)) ∨
      (X % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - 5 * ((X : ℤ) ^ 4 + 68 * (Y : ℤ) ^ 4)) ∨
      (Y % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 + 5 * (4 * (X : ℤ) ^ 4 + 17 * (Y : ℤ) ^ 4)) ∨
      (Y % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - 5 * (4 * (X : ℤ) ^ 4 + 17 * (Y : ℤ) ^ 4))) :
    False := by
  have hv8 : (v : ZMod 8) ^ 2 = 1 := mod8_sq_of_odd_nat v hv
  have aux1 : ∀ x y : ZMod 8, x * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 + 5 * (x ^ 4 + 68 * y ^ 4) ≠ 1 := by decide
  have aux2 : ∀ x y : ZMod 8, x * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - 5 * (x ^ 4 + 68 * y ^ 4) ≠ 1 := by decide
  have aux3 : ∀ x y : ZMod 8, y * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 + 5 * (4 * x ^ 4 + 17 * y ^ 4) ≠ 1 := by decide
  have aux4 : ∀ x y : ZMod 8, y * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - 5 * (4 * x ^ 4 + 17 * y ^ 4) ≠ 1 := by decide
  rcases hcase with ⟨hX, heq⟩ | ⟨hX, heq⟩ | ⟨hY, heq⟩ | ⟨hY, heq⟩
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux1 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero X hX) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux2 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero X hX) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux3 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero Y hY) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux4 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero Y hY) (by rw [← hm, hv8])

private lemma mod8_rama1_neg_impossible (v X Y : ℕ) (hv : v % 2 = 1)
    (hcase :
      (X % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - ((X : ℤ) ^ 4 + 1700 * (Y : ℤ) ^ 4)) ∨
      (Y % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - (4 * (X : ℤ) ^ 4 + 425 * (Y : ℤ) ^ 4)) ∨
      (X % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - (25 * (X : ℤ) ^ 4 + 68 * (Y : ℤ) ^ 4)) ∨
      (Y % 2 = 1 ∧ (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - (100 * (X : ℤ) ^ 4 + 17 * (Y : ℤ) ^ 4))) :
    False := by
  have hv8 : (v : ZMod 8) ^ 2 = 1 := mod8_sq_of_odd_nat v hv
  have aux1 : ∀ x y : ZMod 8, x * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - (x ^ 4 + 1700 * y ^ 4) ≠ 1 := by decide
  have aux2 : ∀ x y : ZMod 8, y * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - (4 * x ^ 4 + 425 * y ^ 4) ≠ 1 := by decide
  have aux3 : ∀ x y : ZMod 8, x * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - (25 * x ^ 4 + 68 * y ^ 4) ≠ 1 := by decide
  have aux4 : ∀ x y : ZMod 8, y * 2 ≠ 0 → 84 * x ^ 2 * y ^ 2 - (100 * x ^ 4 + 17 * y ^ 4) ≠ 1 := by decide
  rcases hcase with ⟨hX, heq⟩ | ⟨hY, heq⟩ | ⟨hX, heq⟩ | ⟨hY, heq⟩
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux1 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero X hX) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux2 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero Y hY) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux3 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero X hX) (by rw [← hm, hv8])
  · have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq; push_cast at hm
    exact aux4 (X : ZMod 8) (Y : ZMod 8) (mod8_odd_mul2_ne_zero Y hY) (by rw [← hm, hv8])

private lemma no_sq_eq_2_mul_sq_mod5 (w z : ℕ) (h5 : ¬ (5 ∣ z))
    (hmod : (w : ZMod 5) ^ 2 = 2 * (z : ZMod 5) ^ 2) : False := by
  have hz0 : (z : ZMod 5) ≠ 0 := fun h => h5 ((ZMod.natCast_eq_zero_iff z 5).mp h)
  have aux : ∀ a b : ZMod 5, b ≠ 0 → a ^ 2 ≠ 2 * b ^ 2 := by decide
  exact aux (w : ZMod 5) (z : ZMod 5) hz0 hmod

/-! ### 6. Lema auxiliar de coprimalidad para los 4 factores positivos de Rama I -/

private lemma coprime_of_odd_and_pow2_lincomb (f1 f2 X Y : ℕ)
    (hcopXY : Nat.Coprime X Y)
    (hf1_odd : f1 % 2 = 1)
    (hcombX : ∀ p : ℕ, Nat.Prime p → p ∣ f1 → p ∣ f2 → p ∣ 16 * X ^ 2)
    (hcombY : ∀ p : ℕ, Nat.Prime p → p ∣ f1 → p ∣ f2 → p ∣ 16 * Y ^ 2) :
    Nat.Coprime f1 f2 := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
  have hp1 : p ∣ f1 := dvd_trans hpdvd (Nat.gcd_dvd_left f1 f2)
  have hp2 : p ∣ f2 := dvd_trans hpdvd (Nat.gcd_dvd_right f1 f2)
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    obtain ⟨k, hk⟩ := hp1; omega
  have hp_not16 : ¬ (p ∣ 16) := by
    intro h16
    have : p ∣ 2 ^ 4 := by simpa using h16
    have h2 := hp.dvd_of_dvd_pow this
    have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 2)).mp h2
    exact hp_ne2 this
  have hpX2 : p ∣ X ^ 2 := (hp.dvd_mul.mp (hcombX p hp hp1 hp2)).resolve_left hp_not16
  have hpY2 : p ∣ Y ^ 2 := (hp.dvd_mul.mp (hcombY p hp hp1 hp2)).resolve_left hp_not16
  have hpX : p ∣ X := hp.dvd_of_dvd_pow hpX2
  have hpY : p ∣ Y := hp.dvd_of_dvd_pow hpY2
  have hpg : p ∣ Nat.gcd X Y := Nat.dvd_gcd hpX hpY
  rw [hcopXY.gcd_eq_one] at hpg
  exact hp.not_dvd_one hpg

/-! ### 7. Lemas modulares de las 5 ramas y teorema central de descenso infinito -/

private lemma cuartica_u_even (u v : ℕ) (b : ℤ) (hv_odd : v % 2 = 1)
    (heq : b ^ 2 = (v : ℤ) ^ 4 - 42 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 16 * (u : ℤ) ^ 4) :
    u % 2 = 0 := by
  by_contra hu_ne
  have hu_odd : u % 2 = 1 := by omega
  have hv8 : (v : ZMod 8) ^ 2 = 1 := mod8_sq_of_odd_nat v hv_odd
  have hu8 : (u : ZMod 8) ^ 2 = 1 := mod8_sq_of_odd_nat u hu_odd
  have hm := congrArg (fun z : ℤ => (z : ZMod 8)) heq
  push_cast at hm
  have hb8 : (b : ZMod 8) ^ 2 = 7 := by
    have hv4 : (v : ZMod 8) ^ 4 = 1 := by
      calc (v : ZMod 8) ^ 4 = ((v : ZMod 8) ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hv8]
      _ = 1 := by norm_num
    have hu4 : (u : ZMod 8) ^ 4 = 1 := by
      calc (u : ZMod 8) ^ 4 = ((u : ZMod 8) ^ 2) ^ 2 := by ring
      _ = 1 ^ 2 := by rw [hu8]
      _ = 1 := by norm_num
    rw [hm, hv4, hu4, hv8, hu8]
    decide
  have aux : ∀ x : ZMod 8, x ^ 2 ≠ 7 := by decide
  exact aux (b : ZMod 8) hb8

private lemma cuartica_rama1_pos_1_10 (v X Y : ℕ)
    (hX_odd : X % 2 = 1) (hcopXY : Nat.Coprime X Y) (hY_pos : 0 < Y)
    (hv2_fac : v ^ 2 = (X ^ 2 + 34 * Y ^ 2) * (X ^ 2 + 50 * Y ^ 2)) :
    ∃ s' t' : ℕ, 0 < s' ∧ s' ≤ Y ∧ t' % 2 = 1 ∧ Nat.Coprime s' t' ∧
      (X : ℤ) ^ 2 = (t' : ℤ) ^ 4 - 42 * (s' : ℤ) ^ 2 * (t' : ℤ) ^ 2 + 16 * (s' : ℤ) ^ 4 := by
  have hX2_odd : X ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hX_odd]
  have hf1_odd : (X ^ 2 + 34 * Y ^ 2) % 2 = 1 := by omega
  have hcop_f : Nat.Coprime (X ^ 2 + 34 * Y ^ 2) (X ^ 2 + 50 * Y ^ 2) := by
    apply coprime_of_odd_and_pow2_lincomb _ _ X Y hcopXY hf1_odd
    · intro p _ hp1 hp2
      have : p ∣ 25 * (X ^ 2 + 34 * Y ^ 2) - 17 * (X ^ 2 + 50 * Y ^ 2) :=
        Nat.dvd_sub (dvd_mul_of_dvd_right hp1 25) (dvd_mul_of_dvd_right hp2 17)
      have heqX : 25 * (X ^ 2 + 34 * Y ^ 2) - 17 * (X ^ 2 + 50 * Y ^ 2) = 8 * X ^ 2 := by omega
      rw [heqX] at this; exact dvd_trans this ⟨2, by ring⟩
    · intro p _ hp1 hp2
      have : p ∣ (X ^ 2 + 50 * Y ^ 2) - (X ^ 2 + 34 * Y ^ 2) := Nat.dvd_sub hp2 hp1
      have heqY : (X ^ 2 + 50 * Y ^ 2) - (X ^ 2 + 34 * Y ^ 2) = 16 * Y ^ 2 := by omega
      rw [heqY] at this; exact this
  obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := nat_coprime_mul_eq_sq _ _ v hcop_f hv2_fac.symm
  have hw1_odd : w1 % 2 = 1 := nat_odd_of_sq_odd (by rwa [← hw1])
  have hw2_odd : w2 % 2 = 1 := by
    have hf2_odd : (X ^ 2 + 50 * Y ^ 2) % 2 = 1 := by omega
    exact nat_odd_of_sq_odd (by rwa [← hw2])
  have hcop_w2w1 : Nat.Coprime w2 w1 := by
    have h1 : Nat.Coprime (w2 ^ 2) (w1 ^ 2) := by rw [← hw1, ← hw2]; exact hcop_f.symm
    exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) w2 (w1 ^ 2)).mp h1 |>
      fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) w2 w1).mp h2
  have hdiff : w2 ^ 2 = w1 ^ 2 + 16 * Y ^ 2 := by omega
  obtain ⟨s', t', hs'_pos, ht'_odd, hcop_s't', hs't'Y, _, hw1_z⟩ :=
    param_diff_sq_16 w2 w1 Y hw2_odd hw1_odd hcop_w2w1 hY_pos hdiff
  have hs'_le_Y : s' ≤ Y := by
    have ht'_pos : 0 < t' := by omega
    nlinarith
  have hX_quartic : (X : ℤ) ^ 2 =
      (t' : ℤ) ^ 4 - 42 * (s' : ℤ) ^ 2 * (t' : ℤ) ^ 2 + 16 * (s' : ℤ) ^ 4 := by
    have hY_z : (Y : ℤ) = (s' : ℤ) * (t' : ℤ) := by exact_mod_cast hs't'Y.symm
    have hw1_z0 : (X : ℤ) ^ 2 + 34 * (Y : ℤ) ^ 2 = (w1 : ℤ) ^ 2 := by exact_mod_cast hw1
    have hX2_z : (X : ℤ) ^ 2 = (w1 : ℤ) ^ 2 - 34 * (Y : ℤ) ^ 2 := by linarith
    rw [hX2_z, hw1_z, hY_z]; ring
  exact ⟨s', t', hs'_pos, hs'_le_Y, ht'_odd, hcop_s't', hX_quartic⟩

private lemma cuartica_rama1_pos_2_5 (v X Y : ℕ)
    (hY_odd : Y % 2 = 1) (h5nX : ¬ (5 ∣ X)) (hcopXY : Nat.Coprime X Y)
    (hv2_fac : v ^ 2 = (2 * X ^ 2 + 17 * Y ^ 2) * (2 * X ^ 2 + 25 * Y ^ 2)) :
    False := by
  have hY2_odd : Y ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hY_odd]
  have hf1_odd : (2 * X ^ 2 + 17 * Y ^ 2) % 2 = 1 := by omega
  have hcop_f : Nat.Coprime (2 * X ^ 2 + 17 * Y ^ 2) (2 * X ^ 2 + 25 * Y ^ 2) := by
    apply coprime_of_odd_and_pow2_lincomb _ _ X Y hcopXY hf1_odd
    · intro p _ hp1 hp2
      have : p ∣ 25 * (2 * X ^ 2 + 17 * Y ^ 2) - 17 * (2 * X ^ 2 + 25 * Y ^ 2) :=
        Nat.dvd_sub (dvd_mul_of_dvd_right hp1 25) (dvd_mul_of_dvd_right hp2 17)
      have heqX : 25 * (2 * X ^ 2 + 17 * Y ^ 2) - 17 * (2 * X ^ 2 + 25 * Y ^ 2) = 16 * X ^ 2 := by omega
      rw [heqX] at this; exact this
    · intro p _ hp1 hp2
      have : p ∣ (2 * X ^ 2 + 25 * Y ^ 2) - (2 * X ^ 2 + 17 * Y ^ 2) := Nat.dvd_sub hp2 hp1
      have heqY : (2 * X ^ 2 + 25 * Y ^ 2) - (2 * X ^ 2 + 17 * Y ^ 2) = 8 * Y ^ 2 := by omega
      rw [heqY] at this; exact dvd_trans this ⟨2, by ring⟩
  obtain ⟨_, ⟨w2, hw2⟩⟩ := nat_coprime_mul_eq_sq _ _ v hcop_f hv2_fac.symm
  have hm := congrArg (fun n : ℕ => (n : ZMod 5)) hw2.symm
  push_cast at hm
  have hmod5 : (w2 : ZMod 5) ^ 2 = 2 * (X : ZMod 5) ^ 2 := by
    simpa only [show (25 : ZMod 5) = 0 by decide, zero_mul, add_zero] using hm
  exact no_sq_eq_2_mul_sq_mod5 w2 X h5nX hmod5

private lemma cuartica_rama1_pos_5_2 (v X Y : ℕ)
    (hX_odd : X % 2 = 1) (h5nY : ¬ (5 ∣ Y)) (hcopXY : Nat.Coprime X Y) (hY_pos : 0 < Y)
    (hv2_fac : v ^ 2 = (X ^ 2 + 2 * Y ^ 2) * (25 * X ^ 2 + 34 * Y ^ 2)) :
    ∃ s' t' : ℕ, 0 < s' ∧ s' ≤ Y ∧ t' % 2 = 1 ∧ Nat.Coprime s' t' ∧
      (5 * (X : ℤ)) ^ 2 = (t' : ℤ) ^ 4 - 42 * (s' : ℤ) ^ 2 * (t' : ℤ) ^ 2 + 16 * (s' : ℤ) ^ 4 := by
  have hX2_odd : X ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hX_odd]
  have hf1_odd : (X ^ 2 + 2 * Y ^ 2) % 2 = 1 := by omega
  have hcop_f : Nat.Coprime (X ^ 2 + 2 * Y ^ 2) (25 * X ^ 2 + 34 * Y ^ 2) := by
    apply coprime_of_odd_and_pow2_lincomb _ _ X Y hcopXY hf1_odd
    · intro p _ hp1 hp2
      have : p ∣ (25 * X ^ 2 + 34 * Y ^ 2) - 17 * (X ^ 2 + 2 * Y ^ 2) :=
        Nat.dvd_sub hp2 (dvd_mul_of_dvd_right hp1 17)
      have heqX : (25 * X ^ 2 + 34 * Y ^ 2) - 17 * (X ^ 2 + 2 * Y ^ 2) = 8 * X ^ 2 := by omega
      rw [heqX] at this; exact dvd_trans this ⟨2, by ring⟩
    · intro p _ hp1 hp2
      have : p ∣ 25 * (X ^ 2 + 2 * Y ^ 2) - (25 * X ^ 2 + 34 * Y ^ 2) :=
        Nat.dvd_sub (dvd_mul_of_dvd_right hp1 25) hp2
      have heqY : 25 * (X ^ 2 + 2 * Y ^ 2) - (25 * X ^ 2 + 34 * Y ^ 2) = 16 * Y ^ 2 := by omega
      rw [heqY] at this; exact this
  obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := nat_coprime_mul_eq_sq _ _ v hcop_f hv2_fac.symm
  have hw1_odd : w1 % 2 = 1 := nat_odd_of_sq_odd (by rwa [← hw1])
  have hw2_odd : w2 % 2 = 1 := by
    have hf2_odd : (25 * X ^ 2 + 34 * Y ^ 2) % 2 = 1 := by omega
    exact nat_odd_of_sq_odd (by rwa [← hw2])
  have hcop_w1w2 : Nat.Coprime w1 w2 := by
    have h1 : Nat.Coprime (w1 ^ 2) (w2 ^ 2) := by rw [← hw1, ← hw2]; exact hcop_f
    exact (Nat.coprime_pow_left_iff (by norm_num : 0 < 2) w1 (w2 ^ 2)).mp h1 |>
      fun h2 => (Nat.coprime_pow_right_iff (by norm_num : 0 < 2) w1 w2).mp h2
  have h5nw2 : ¬ (5 ∣ w2) := by
    intro h5w2
    have h5_rhs : 5 ∣ 25 * X ^ 2 + 34 * Y ^ 2 := by
      rw [hw2]; exact dvd_pow h5w2 (by norm_num)
    have h5_34Y2 : 5 ∣ 34 * Y ^ 2 := by
      have : 34 * Y ^ 2 = (25 * X ^ 2 + 34 * Y ^ 2) - 25 * X ^ 2 := by omega
      rw [this]; exact Nat.dvd_sub h5_rhs ⟨5 * X ^ 2, by ring⟩
    have h5p : Nat.Prime 5 := by norm_num
    have h5Y2 : 5 ∣ Y ^ 2 := (h5p.dvd_mul.mp h5_34Y2).resolve_left (by norm_num)
    exact h5nY (h5p.dvd_of_dvd_pow h5Y2)
  have hcop_5w1_w2 : Nat.Coprime (5 * w1) w2 := by
    have h5cop : Nat.Coprime 5 w2 :=
      (Nat.Prime.coprime_iff_not_dvd (by norm_num : Nat.Prime 5)).mpr h5nw2
    exact h5cop.mul_left hcop_w1w2
  have h5w1_odd : (5 * w1) % 2 = 1 := by omega
  have hdiff : (5 * w1) ^ 2 = w2 ^ 2 + 16 * Y ^ 2 := by nlinarith
  obtain ⟨s', t', hs'_pos, ht'_odd, hcop_s't', hs't'Y, h5w1_eq, _⟩ :=
    param_diff_sq_16 (5 * w1) w2 Y h5w1_odd hw2_odd hcop_5w1_w2 hY_pos hdiff
  have hs'_le_Y : s' ≤ Y := by
    have ht'_pos : 0 < t' := by omega
    nlinarith
  have h5X_quartic : (5 * (X : ℤ)) ^ 2 =
      (t' : ℤ) ^ 4 - 42 * (s' : ℤ) ^ 2 * (t' : ℤ) ^ 2 + 16 * (s' : ℤ) ^ 4 := by
    have hY_z : (Y : ℤ) = (s' : ℤ) * (t' : ℤ) := by exact_mod_cast hs't'Y.symm
    have h5w1_z : 5 * (w1 : ℤ) = (t' : ℤ) ^ 2 + 4 * (s' : ℤ) ^ 2 := by exact_mod_cast h5w1_eq
    have hw1_z0 : (X : ℤ) ^ 2 + 2 * (Y : ℤ) ^ 2 = (w1 : ℤ) ^ 2 := by exact_mod_cast hw1
    have h5X2_z : (5 * (X : ℤ)) ^ 2 = (5 * (w1 : ℤ)) ^ 2 - 50 * (Y : ℤ) ^ 2 := by linarith
    rw [h5X2_z, h5w1_z, hY_z]; ring
  exact ⟨s', t', hs'_pos, hs'_le_Y, ht'_odd, hcop_s't', h5X_quartic⟩

private lemma cuartica_rama1_pos_10_1 (v X Y : ℕ)
    (hY_odd : Y % 2 = 1) (h5nY : ¬ (5 ∣ Y)) (hcopXY : Nat.Coprime X Y)
    (hv2_fac : v ^ 2 = (2 * X ^ 2 + Y ^ 2) * (50 * X ^ 2 + 17 * Y ^ 2)) :
    False := by
  have hY2_odd : Y ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hY_odd]
  have hf1_odd : (2 * X ^ 2 + Y ^ 2) % 2 = 1 := by omega
  have hcop_f : Nat.Coprime (2 * X ^ 2 + Y ^ 2) (50 * X ^ 2 + 17 * Y ^ 2) := by
    apply coprime_of_odd_and_pow2_lincomb _ _ X Y hcopXY hf1_odd
    · intro p _ hp1 hp2
      have : p ∣ (50 * X ^ 2 + 17 * Y ^ 2) - 17 * (2 * X ^ 2 + Y ^ 2) :=
        Nat.dvd_sub hp2 (dvd_mul_of_dvd_right hp1 17)
      have heqX : (50 * X ^ 2 + 17 * Y ^ 2) - 17 * (2 * X ^ 2 + Y ^ 2) = 16 * X ^ 2 := by omega
      rw [heqX] at this; exact this
    · intro p _ hp1 hp2
      have : p ∣ 25 * (2 * X ^ 2 + Y ^ 2) - (50 * X ^ 2 + 17 * Y ^ 2) :=
        Nat.dvd_sub (dvd_mul_of_dvd_right hp1 25) hp2
      have heqY : 25 * (2 * X ^ 2 + Y ^ 2) - (50 * X ^ 2 + 17 * Y ^ 2) = 8 * Y ^ 2 := by omega
      rw [heqY] at this; exact dvd_trans this ⟨2, by ring⟩
  obtain ⟨_, ⟨w2, hw2⟩⟩ := nat_coprime_mul_eq_sq _ _ v hcop_f hv2_fac.symm
  have hm := congrArg (fun n : ℕ => (n : ZMod 5)) hw2.symm
  push_cast at hm
  have hmod5 : (w2 : ZMod 5) ^ 2 = 2 * (Y : ZMod 5) ^ 2 := by
    simpa only [show (50 : ZMod 5) = 0 by decide, zero_mul, zero_add,
                show (17 : ZMod 5) = 2 by decide] using hm
  exact no_sq_eq_2_mul_sq_mod5 w2 Y h5nY hmod5

private lemma cuartica_rama2_d5 (v w sN tN : ℕ) (S T : ℤ)
    (hv_odd : v % 2 = 1)
    (hsN : sN = S.natAbs) (htN : tN = T.natAbs)
    (hST_sum : S + T = (v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2)
    (hST_sign : (0 < S ∧ 0 < T) ∨ (S < 0 ∧ T < 0))
    (hsNtN_mul : sN * tN = 17 * (10 * w ^ 2) ^ 2)
    (hd5 : Nat.gcd sN tN = 5) :
    False := by
  have h5sN : 5 ∣ sN := hd5 ▸ Nat.gcd_dvd_left sN tN
  have h5tN : 5 ∣ tN := hd5 ▸ Nat.gcd_dvd_right sN tN
  obtain ⟨s1, hs1⟩ := h5sN
  obtain ⟨t1, ht1⟩ := h5tN
  have hcop_s1t1 : Nat.Coprime s1 t1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have h1 : 5 * Nat.gcd s1 t1 = 5 := by
      calc 5 * Nat.gcd s1 t1 = Nat.gcd (5 * s1) (5 * t1) := (Nat.gcd_mul_left 5 s1 t1).symm
      _ = Nat.gcd sN tN := by rw [← hs1, ← ht1]
      _ = 5 := hd5
    omega
  have hs1t1_mul : s1 * t1 = 17 * (2 * w ^ 2) ^ 2 := by
    have : 25 * (s1 * t1) = 25 * (17 * (2 * w ^ 2) ^ 2) := by
      calc 25 * (s1 * t1) = (5 * s1) * (5 * t1) := by ring
      _ = sN * tN := by rw [← hs1, ← ht1]
      _ = 17 * (10 * w ^ 2) ^ 2 := hsNtN_mul
      _ = 25 * (17 * (2 * w ^ 2) ^ 2) := by ring
    exact Nat.eq_of_mul_eq_mul_left (by norm_num) this
  obtain ⟨A, B, hcopAB, hAB, hAB_cases⟩ :=
    nat_coprime_mul_eq_prime_mul_sq 17 s1 t1 (2 * w ^ 2) (by norm_num) hcop_s1t1 hs1t1_mul
  have hsum_s1t1 : s1 + t1 = A ^ 2 + 17 * B ^ 2 := by
    rcases hAB_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; ring
  obtain ⟨X, Y, _hcopXY, hXYw, hXY_cases⟩ :=
    nat_coprime_mul_eq_prime_mul_sq 2 A B w (by norm_num) hcopAB hAB
  have hsum_nat : sN + tN = 5 * (A ^ 2 + 17 * B ^ 2) := by omega
  have hsumz : (sN : ℤ) + (tN : ℤ) = 5 * ((A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2) := by
    exact_mod_cast hsum_nat
  have hwz : (w : ℤ) = (X : ℤ) * (Y : ℤ) := by exact_mod_cast hXYw.symm
  rcases hST_sign with ⟨hS_pos, hT_pos⟩ | ⟨hS_neg, hT_neg⟩
  · have hs : (sN : ℤ) = S := by rw [hsN]; simp [abs_of_pos hS_pos]
    have ht : (tN : ℤ) = T := by rw [htN]; simp [abs_of_pos hT_pos]
    have hv2_eq : (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 + 5 * ((A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2) := by
      rw [hwz] at hST_sum; linarith
    rcases hXY_cases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hX_odd : X % 2 = 1 := by
        by_contra h; have h2X : 2 ∣ X := by omega
        have h2A : 2 ∣ A := by rw [hA]; exact dvd_pow h2X (by norm_num)
        have h2B : 2 ∣ B := by rw [hB]; exact ⟨Y ^ 2, rfl⟩
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcopAB.gcd_eq_one] at h2g; omega
      apply mod8_rama2_impossible v X Y hv_odd
      left; refine ⟨hX_odd, ?_⟩
      have hAz : (A : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hA
      have hBz : (B : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
      rw [hAz, hBz] at hv2_eq; linarith
    · have hX_odd : X % 2 = 1 := by
        by_contra h; have h2X : 2 ∣ X := by omega
        have h2A : 2 ∣ A := by rw [hA]; exact ⟨Y ^ 2, rfl⟩
        have h2B : 2 ∣ B := by rw [hB]; exact dvd_pow h2X (by norm_num)
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcopAB.gcd_eq_one] at h2g; omega
      apply mod8_rama2_impossible v Y X hv_odd
      right; right; left; refine ⟨hX_odd, ?_⟩
      have hAz : (A : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hA
      have hBz : (B : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hB
      rw [hAz, hBz] at hv2_eq; linarith
  · have hs : (sN : ℤ) = -S := by rw [hsN]; simp [abs_of_neg hS_neg]
    have ht : (tN : ℤ) = -T := by rw [htN]; simp [abs_of_neg hT_neg]
    have hv2_eq : (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - 5 * ((A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2) := by
      rw [hwz] at hST_sum; linarith
    rcases hXY_cases with ⟨hA, hB⟩ | ⟨hA, hB⟩
    · have hX_odd : X % 2 = 1 := by
        by_contra h; have h2X : 2 ∣ X := by omega
        have h2A : 2 ∣ A := by rw [hA]; exact dvd_pow h2X (by norm_num)
        have h2B : 2 ∣ B := by rw [hB]; exact ⟨Y ^ 2, rfl⟩
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcopAB.gcd_eq_one] at h2g; omega
      apply mod8_rama2_impossible v X Y hv_odd
      right; left; refine ⟨hX_odd, ?_⟩
      have hAz : (A : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hA
      have hBz : (B : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
      rw [hAz, hBz] at hv2_eq; linarith
    · have hX_odd : X % 2 = 1 := by
        by_contra h; have h2X : 2 ∣ X := by omega
        have h2A : 2 ∣ A := by rw [hA]; exact ⟨Y ^ 2, rfl⟩
        have h2B : 2 ∣ B := by rw [hB]; exact dvd_pow h2X (by norm_num)
        have h2g : 2 ∣ Nat.gcd A B := Nat.dvd_gcd h2A h2B
        rw [hcopAB.gcd_eq_one] at h2g; omega
      apply mod8_rama2_impossible v Y X hv_odd
      right; right; right; refine ⟨hX_odd, ?_⟩
      have hAz : (A : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hA
      have hBz : (B : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hB
      rw [hAz, hBz] at hv2_eq; linarith

/-- No existen `u, v : ℕ` y `b : ℤ` con `0 < u`, `v` impar y `Nat.Coprime u v` tales que
    `b ^ 2 = v ^ 4 - 42 * u ^ 2 * v ^ 2 + 16 * u ^ 4`. -/
theorem no_solucion_cuartica_153 :
    ∀ u : ℕ, ∀ v : ℕ, ∀ b : ℤ,
      0 < u → v % 2 = 1 → Nat.Coprime u v →
      b ^ 2 = (v : ℤ) ^ 4 - 42 * (u : ℤ) ^ 2 * (v : ℤ) ^ 2 + 16 * (u : ℤ) ^ 4 →
      False := by
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro v b hu_pos hv_odd hcop heq
    have hu_even : u % 2 = 0 := cuartica_u_even u v b hv_odd heq
    set w := u / 2
    have hu_eq : u = 2 * w := by omega
    have hw_pos : 0 < w := by omega
    have hw_lt_u : w < u := by omega
    have hcop_vw : Nat.Coprime v w := by
      rw [hu_eq] at hcop
      exact (hcop.coprime_dvd_left ⟨2, by ring⟩).symm
    have hkey : ((v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2) ^ 2 - b ^ 2 = 17 * 400 * (w : ℤ) ^ 4 := by
      have huz : (u : ℤ) = 2 * (w : ℤ) := by omega
      rw [huz] at heq
      linarith
    have hb_odd : b % 2 = 1 := by
      have hv2_odd : (v : ℤ) ^ 2 % 8 = 1 := int_sq_mod8_of_odd (v : ℤ) (by omega)
      have hterm : ((v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2) % 2 = 1 := by omega
      have hsq : ((v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2) ^ 2 % 8 = 1 := int_sq_mod8_of_odd _ hterm
      have hb2_odd : b ^ 2 % 2 = 1 := by
        have : b ^ 2 = ((v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2) ^ 2 - 17 * 400 * (w : ℤ) ^ 4 := by linarith
        omega
      by_contra h
      have hbe : b % 2 = 0 := by omega
      rcases Int.dvd_of_emod_eq_zero hbe with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 2 * (2 * k ^ 2) := by ring
      omega
    set M : ℤ := (v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2
    have hM_def : M = (v : ℤ) ^ 2 - 84 * (w : ℤ) ^ 2 := rfl
    have hM_odd : M % 2 = 1 := by
      have hv8 : (v : ℤ) ^ 2 % 8 = 1 := int_sq_mod8_of_odd (v : ℤ) (by omega)
      omega
    set S : ℤ := (M + b) / 2
    set T : ℤ := (M - b) / 2
    have h2S : 2 * S = M + b := by omega
    have h2T : 2 * T = M - b := by omega
    have hST_sum : S + T = M := by linarith
    have hST_mul : S * T = 17 * 100 * (w : ℤ) ^ 4 := by
      have h4 : (2 * S) * (2 * T) = M ^ 2 - b ^ 2 := by rw [h2S, h2T]; ring
      linarith
    have hST_pos : 0 < S * T := by rw [hST_mul]; positivity
    have hST_sign : (0 < S ∧ 0 < T) ∨ (S < 0 ∧ T < 0) := by
      rcases lt_trichotomy S 0 with hSlt | hS0 | hSgt
      · exact Or.inr ⟨hSlt, by nlinarith⟩
      · rw [hS0] at hST_pos; simp at hST_pos
      · exact Or.inl ⟨hSgt, by nlinarith⟩
    set sN := S.natAbs
    set tN := T.natAbs
    have hsNtN_mul : sN * tN = 17 * (10 * w ^ 2) ^ 2 := by
      have hz : ((sN * tN : ℕ) : ℤ) = ((17 * (10 * w ^ 2) ^ 2 : ℕ) : ℤ) := by
        push_cast
        have hmul_abs : ((sN : ℤ) * (tN : ℤ)) = |S * T| := by
          rw [abs_mul]; simp [sN, tN]
        rw [hmul_abs, abs_of_pos hST_pos, hST_mul]; ring
      exact Int.ofNat.inj hz
    set d := Nat.gcd sN tN
    have hd_dvd_M : (d : ℤ) ∣ M := by
      have hds : (d : ℤ) ∣ S := Int.natCast_dvd.mpr (Nat.gcd_dvd_left sN tN)
      have hdt : (d : ℤ) ∣ T := Int.natCast_dvd.mpr (Nat.gcd_dvd_right sN tN)
      rw [← hST_sum]; exact dvd_add hds hdt
    have hd_only5 : ∀ p : ℕ, Nat.Prime p → p ∣ d → p = 5 := by
      intro p hp hpd
      have hps : p ∣ sN := dvd_trans hpd (Nat.gcd_dvd_left sN tN)
      have hpt : p ∣ tN := dvd_trans hpd (Nat.gcd_dvd_right sN tN)
      have hpM : (p : ℤ) ∣ M := dvd_trans (Int.ofNat_dvd.mpr hpd) hd_dvd_M
      have hp_ne2 : p ≠ 2 := by intro h2; subst h2; rcases hpM with ⟨k, hk⟩; omega
      have hp2_dvd : p ^ 2 ∣ 17 * (10 * w ^ 2) ^ 2 := by
        rw [← hsNtN_mul]; simpa [sq] using mul_dvd_mul hps hpt
      have hp_dvd_prod : p ∣ 17 * (10 * w ^ 2) ^ 2 := dvd_trans ⟨p, by ring⟩ hp2_dvd
      rcases hp.dvd_mul.mp hp_dvd_prod with hp17 | hp10w
      · have hp_eq17 : p = 17 :=
          (Nat.prime_dvd_prime_iff_eq hp (by norm_num : Nat.Prime 17)).mp hp17
        subst hp_eq17
        have h17_dvd_10w2 : 17 ∣ (10 * w ^ 2) ^ 2 := by
          obtain ⟨q, hq⟩ := hp2_dvd; exact ⟨q, by linarith⟩
        have h17_dvd_10w : 17 ∣ 10 * w ^ 2 :=
          (by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17_dvd_10w2
        have h17_w2 : 17 ∣ w ^ 2 :=
          ((by norm_num : Nat.Prime 17).dvd_mul.mp h17_dvd_10w).resolve_left (by norm_num)
        have h17_w : 17 ∣ w := (by norm_num : Nat.Prime 17).dvd_of_dvd_pow h17_w2
        have h17_v2 : (17 : ℤ) ∣ (v : ℤ) ^ 2 := by
          have hwz : (17 : ℤ) ∣ (w : ℤ) := Int.ofNat_dvd.mpr h17_w
          have : (v : ℤ) ^ 2 = M + 84 * (w : ℤ) ^ 2 := by linarith
          rw [this]; exact dvd_add hpM (dvd_mul_of_dvd_right (dvd_pow hwz (by norm_num)) 84)
        have h17_v : 17 ∣ v :=
          (by norm_num : Nat.Prime 17).dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa using h17_v2))
        have h17g : 17 ∣ Nat.gcd v w := Nat.dvd_gcd h17_v h17_w
        rw [hcop_vw.gcd_eq_one] at h17g; omega
      · have hp_10w : p ∣ 10 * w ^ 2 := hp.dvd_of_dvd_pow hp10w
        rcases hp.dvd_mul.mp hp_10w with hp10 | hpw2
        · rcases hp.dvd_mul.mp (by simpa using hp10 : p ∣ 2 * 5) with hp2 | hp5
          · exfalso; exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp2)
          · exact (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp hp5
        · exfalso
          have hpw : p ∣ w := hp.dvd_of_dvd_pow hpw2
          have hpv2 : (p : ℤ) ∣ (v : ℤ) ^ 2 := by
            have hwz : (p : ℤ) ∣ (w : ℤ) := Int.ofNat_dvd.mpr hpw
            have : (v : ℤ) ^ 2 = M + 84 * (w : ℤ) ^ 2 := by linarith
            rw [this]; exact dvd_add hpM (dvd_mul_of_dvd_right (dvd_pow hwz (by norm_num)) 84)
          have hpv : p ∣ v := hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa using hpv2))
          have hpg : p ∣ Nat.gcd v w := Nat.dvd_gcd hpv hpw
          rw [hcop_vw.gcd_eq_one] at hpg; exact hp.not_dvd_one hpg
    have h25_not_d : ¬ (25 ∣ d) := by
      intro h25
      have h25s : 25 ∣ sN := dvd_trans h25 (Nat.gcd_dvd_left sN tN)
      have h25t : 25 ∣ tN := dvd_trans h25 (Nat.gcd_dvd_right sN tN)
      have h625 : 625 ∣ 17 * (10 * w ^ 2) ^ 2 := by rw [← hsNtN_mul]; exact mul_dvd_mul h25s h25t
      have h5w4 : 5 ∣ 17 * 4 * w ^ 4 := by
        obtain ⟨q, hq⟩ := h625; exact ⟨q * 5, by linarith⟩
      have h5p : Nat.Prime 5 := by norm_num
      have h5w : 5 ∣ w := by
        have h1 : 5 ∣ w ^ 4 := (h5p.dvd_mul.mp (by simpa [mul_assoc] using h5w4)).resolve_left (by norm_num)
        exact h5p.dvd_of_dvd_pow h1
      have h5M : (5 : ℤ) ∣ M := dvd_trans (Int.ofNat_dvd.mpr (dvd_trans (by norm_num : 5 ∣ 25) h25)) hd_dvd_M
      have h5v2 : (5 : ℤ) ∣ (v : ℤ) ^ 2 := by
        have hwz : (5 : ℤ) ∣ (w : ℤ) := Int.ofNat_dvd.mpr h5w
        have : (v : ℤ) ^ 2 = M + 84 * (w : ℤ) ^ 2 := by linarith
        rw [this]; exact dvd_add h5M (dvd_mul_of_dvd_right (dvd_pow hwz (by norm_num)) 84)
      have h5v : 5 ∣ v := h5p.dvd_of_dvd_pow (Int.ofNat_dvd.mp (by simpa using h5v2))
      have h5g : 5 ∣ Nat.gcd v w := Nat.dvd_gcd h5v h5w
      rw [hcop_vw.gcd_eq_one] at h5g; omega
    have hd_cases : d = 1 ∨ d = 5 := by
      by_cases hd1 : d = 1
      · exact Or.inl hd1
      · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
        have hp5 : p = 5 := hd_only5 p hp hpd
        subst hp5
        obtain ⟨q, hq⟩ := hpd
        by_cases hq1 : q = 1
        · exact Or.inr (by omega)
        · exfalso
          obtain ⟨r, hr, hrq⟩ := Nat.exists_prime_and_dvd hq1
          have hrd : r ∣ d := dvd_trans hrq ⟨5, by linarith⟩
          have hr5 : r = 5 := hd_only5 r hr hrd
          subst hr5
          obtain ⟨m, hm⟩ := hrq
          exact h25_not_d ⟨m, by linarith⟩
    rcases hd_cases with hd1 | hd5
    · -- ==================== RAMA I: d = 1 ====================
      have hcop_stN : Nat.Coprime sN tN := Nat.coprime_iff_gcd_eq_one.mpr hd1
      obtain ⟨A, B, hcopAB, hAB, hAB_cases⟩ :=
        nat_coprime_mul_eq_prime_mul_sq 17 sN tN (10 * w ^ 2) (by norm_num) hcop_stN hsNtN_mul
      have hsum_abs : sN + tN = A ^ 2 + 17 * B ^ 2 := by
        rcases hAB_cases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2]; ring
      obtain ⟨X, Y, hcopXY, hXYw, hXY_cases⟩ := nat_coprime_mul_eq_10_mul_sq A B w hcopAB hAB
      have hwz : (w : ℤ) = (X : ℤ) * (Y : ℤ) := by exact_mod_cast hXYw.symm
      have hsumz : (sN : ℤ) + (tN : ℤ) = (A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2 := by exact_mod_cast hsum_abs
      rcases hST_sign with ⟨hS_pos, hT_pos⟩ | ⟨hS_neg, hT_neg⟩
      · have hs : (sN : ℤ) = S := by simp [sN, abs_of_pos hS_pos]
        have ht : (tN : ℤ) = T := by simp [tN, abs_of_pos hT_pos]
        have hv2_eq : (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 + (A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2 := by
          rw [hwz] at hM_def
          linarith only [hM_def, hST_sum, hs, ht, hsumz]
        have hY_pos : 0 < Y := by
          by_contra h0; have : Y = 0 := by omega
          subst this; simp at hXYw; omega
        have hY_le_w : Y ≤ w := by
          have hX_pos : 0 < X := by
            by_contra h0; have : X = 0 := by omega
            subst this; simp at hXYw; omega
          rw [← hXYw]
          exact Nat.le_mul_of_pos_left Y hX_pos
        rcases hXY_cases with
          ⟨hA, hB, hX_odd, _h5nX⟩ | ⟨hA, hB, hY_odd, h5nX⟩ |
          ⟨hA, hB, hX_odd, h5nY⟩ | ⟨hA, hB, hY_odd, h5nY⟩
        · have hv2_fac : v ^ 2 = (X ^ 2 + 34 * Y ^ 2) * (X ^ 2 + 50 * Y ^ 2) := by
            have hz : ((v ^ 2 : ℕ) : ℤ) = (((X ^ 2 + 34 * Y ^ 2) * (X ^ 2 + 50 * Y ^ 2) : ℕ) : ℤ) := by
              push_cast
              have hAz : (A : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hA
              have hBz : (B : ℤ) = 10 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
              rw [hv2_eq, hAz, hBz]; ring
            exact Int.ofNat.inj hz
          obtain ⟨s', t', hs'_pos, hs'_le_Y, ht'_odd, hcop_s't', hq⟩ :=
            cuartica_rama1_pos_1_10 v X Y hX_odd hcopXY hY_pos hv2_fac
          exact ih s' (by omega) t' (X : ℤ) hs'_pos ht'_odd hcop_s't' hq
        · have hv2_fac : v ^ 2 = (2 * X ^ 2 + 17 * Y ^ 2) * (2 * X ^ 2 + 25 * Y ^ 2) := by
            have hz : ((v ^ 2 : ℕ) : ℤ) = (((2 * X ^ 2 + 17 * Y ^ 2) * (2 * X ^ 2 + 25 * Y ^ 2) : ℕ) : ℤ) := by
              push_cast
              have hAz : (A : ℤ) = 2 * (X : ℤ) ^ 2 := by exact_mod_cast hA
              have hBz : (B : ℤ) = 5 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
              rw [hv2_eq, hAz, hBz]; ring
            exact Int.ofNat.inj hz
          exact cuartica_rama1_pos_2_5 v X Y hY_odd h5nX hcopXY hv2_fac
        · have hv2_fac : v ^ 2 = (X ^ 2 + 2 * Y ^ 2) * (25 * X ^ 2 + 34 * Y ^ 2) := by
            have hz : ((v ^ 2 : ℕ) : ℤ) = (((X ^ 2 + 2 * Y ^ 2) * (25 * X ^ 2 + 34 * Y ^ 2) : ℕ) : ℤ) := by
              push_cast
              have hAz : (A : ℤ) = 5 * (X : ℤ) ^ 2 := by exact_mod_cast hA
              have hBz : (B : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
              rw [hv2_eq, hAz, hBz]; ring
            exact Int.ofNat.inj hz
          obtain ⟨s', t', hs'_pos, hs'_le_Y, ht'_odd, hcop_s't', hq⟩ :=
            cuartica_rama1_pos_5_2 v X Y hX_odd h5nY hcopXY hY_pos hv2_fac
          exact ih s' (by omega) t' (5 * (X : ℤ)) hs'_pos ht'_odd hcop_s't' hq
        · have hv2_fac : v ^ 2 = (2 * X ^ 2 + Y ^ 2) * (50 * X ^ 2 + 17 * Y ^ 2) := by
            have hz : ((v ^ 2 : ℕ) : ℤ) = (((2 * X ^ 2 + Y ^ 2) * (50 * X ^ 2 + 17 * Y ^ 2) : ℕ) : ℤ) := by
              push_cast
              have hAz : (A : ℤ) = 10 * (X : ℤ) ^ 2 := by exact_mod_cast hA
              have hBz : (B : ℤ) = (Y : ℤ) ^ 2 := by exact_mod_cast hB
              rw [hv2_eq, hAz, hBz]; ring
            exact Int.ofNat.inj hz
          exact cuartica_rama1_pos_10_1 v X Y hY_odd h5nY hcopXY hv2_fac
      · have hs : (sN : ℤ) = -S := by simp [sN, abs_of_neg hS_neg]
        have ht : (tN : ℤ) = -T := by simp [tN, abs_of_neg hT_neg]
        have hv2_eq : (v : ℤ) ^ 2 = 84 * (X : ℤ) ^ 2 * (Y : ℤ) ^ 2 - ((A : ℤ) ^ 2 + 17 * (B : ℤ) ^ 2) := by
          rw [hwz] at hM_def
          linarith only [hM_def, hST_sum, hs, ht, hsumz]
        apply mod8_rama1_neg_impossible v X Y hv_odd
        rcases hXY_cases with
          ⟨hA, hB, hX_odd, _⟩ | ⟨hA, hB, hY_odd, _⟩ |
          ⟨hA, hB, hX_odd, _⟩ | ⟨hA, hB, hY_odd, _⟩
        · left; refine ⟨hX_odd, ?_⟩
          have hAz : (A : ℤ) = (X : ℤ) ^ 2 := by exact_mod_cast hA
          have hBz : (B : ℤ) = 10 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
          rw [hv2_eq, hAz, hBz]; ring
        · right; left; refine ⟨hY_odd, ?_⟩
          have hAz : (A : ℤ) = 2 * (X : ℤ) ^ 2 := by exact_mod_cast hA
          have hBz : (B : ℤ) = 5 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
          rw [hv2_eq, hAz, hBz]; ring
        · right; right; left; refine ⟨hX_odd, ?_⟩
          have hAz : (A : ℤ) = 5 * (X : ℤ) ^ 2 := by exact_mod_cast hA
          have hBz : (B : ℤ) = 2 * (Y : ℤ) ^ 2 := by exact_mod_cast hB
          rw [hv2_eq, hAz, hBz]; ring
        · right; right; right; refine ⟨hY_odd, ?_⟩
          have hAz : (A : ℤ) = 10 * (X : ℤ) ^ 2 := by exact_mod_cast hA
          have hBz : (B : ℤ) = (Y : ℤ) ^ 2 := by exact_mod_cast hB
          rw [hv2_eq, hAz, hBz]; ring
    · -- ==================== RAMA II: d = 5 ====================
      exact cuartica_rama2_d5 v w sN tN S T hv_odd rfl rfl (by rw [hST_sum, hM_def]) hST_sign hsNtN_mul hd5

/-! ### 8. Cierre incondicional universal del sistema acoplado `Sistema153` para todo `F` -/

/-- Teorema universal: NO existen enteros `g, b, F, a` con `a ≠ 0` tales que
    `g ^ 2 = F ^ 2 + 16 * a ^ 2` y `b ^ 2 = F ^ 2 - 34 * a ^ 2`. -/
theorem no_solucion_sistema153_universal (g b F a : ℤ)
    (ha : a ≠ 0)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2) :
    False := by
  set d := Nat.gcd F.natAbs a.natAbs
  have haN_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right F.natAbs haN_pos
  have hd_dvd_F : (d : ℤ) ∣ F := Int.natCast_dvd.mpr (Nat.gcd_dvd_left F.natAbs a.natAbs)
  have hd_dvd_a : (d : ℤ) ∣ a := Int.natCast_dvd.mpr (Nat.gcd_dvd_right F.natAbs a.natAbs)
  obtain ⟨F1, hF1⟩ := hd_dvd_F
  obtain ⟨a1, ha1⟩ := hd_dvd_a
  have hd2_dvd_g2 : (d : ℤ) ^ 2 ∣ g ^ 2 := by
    rw [hg, hF1, ha1]; exact ⟨F1 ^ 2 + 16 * a1 ^ 2, by ring⟩
  have hd2_dvd_b2 : (d : ℤ) ^ 2 ∣ b ^ 2 := by
    rw [hb, hF1, ha1]; exact ⟨F1 ^ 2 - 34 * a1 ^ 2, by ring⟩
  have hd_dvd_g : (d : ℤ) ∣ g := by
    have hnat : d ^ 2 ∣ g.natAbs ^ 2 := by
      have : ((d ^ 2 : ℕ) : ℤ) ∣ ((g.natAbs ^ 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_sq] using hd2_dvd_g2
      exact Int.ofNat_dvd.mp this
    exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat)
  have hd_dvd_b : (d : ℤ) ∣ b := by
    have hnat : d ^ 2 ∣ b.natAbs ^ 2 := by
      have : ((d ^ 2 : ℕ) : ℤ) ∣ ((b.natAbs ^ 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_sq] using hd2_dvd_b2
      exact Int.ofNat_dvd.mp this
    exact Int.natCast_dvd.mpr ((Nat.pow_dvd_pow_iff (by norm_num : 2 ≠ 0)).mp hnat)
  obtain ⟨g1, hg1⟩ := hd_dvd_g
  obtain ⟨b1, hb1⟩ := hd_dvd_b
  have hd_ne : (d : ℤ) ≠ 0 := by omega
  have hg1_eq : g1 ^ 2 = F1 ^ 2 + 16 * a1 ^ 2 := by
    have : (d : ℤ) ^ 2 * g1 ^ 2 = (d : ℤ) ^ 2 * (F1 ^ 2 + 16 * a1 ^ 2) := by
      rw [hg1, hF1, ha1] at hg; linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hd_ne) this
  have hb1_eq : b1 ^ 2 = F1 ^ 2 - 34 * a1 ^ 2 := by
    have : (d : ℤ) ^ 2 * b1 ^ 2 = (d : ℤ) ^ 2 * (F1 ^ 2 - 34 * a1 ^ 2) := by
      rw [hb1, hF1, ha1] at hb; linarith
    exact mul_left_cancel₀ (pow_ne_zero 2 hd_ne) this
  set F0 := F1.natAbs
  set a0 := a1.natAbs
  set g0 := g1.natAbs
  have ha0_pos : 0 < a0 := by
    have : a1 ≠ 0 := by intro h0; rw [h0, mul_zero] at ha1; exact ha ha1
    exact Int.natAbs_pos.mpr this
  have hcop_F0a0 : Nat.Coprime F0 a0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hF_abs : F.natAbs = d * F0 := by rw [hF1, Int.natAbs_mul, Int.natAbs_natCast]
    have ha_abs : a.natAbs = d * a0 := by rw [ha1, Int.natAbs_mul, Int.natAbs_natCast]
    have hgcd : d * Nat.gcd F0 a0 = d := by
      calc d * Nat.gcd F0 a0 = Nat.gcd (d * F0) (d * a0) := (Nat.gcd_mul_left d F0 a0).symm
      _ = Nat.gcd F.natAbs a.natAbs := by rw [← hF_abs, ← ha_abs]
      _ = d := rfl
    exact Nat.eq_of_mul_eq_mul_left hd_pos (by simpa using hgcd)
  have hg0_nat : g0 ^ 2 = F0 ^ 2 + 16 * a0 ^ 2 := by
    have hz : ((g0 ^ 2 : ℕ) : ℤ) = ((F0 ^ 2 + 16 * a0 ^ 2 : ℕ) : ℤ) := by
      push_cast; simp [g0, F0, a0, hg1_eq]
    exact Int.ofNat.inj hz
  -- F0 debe ser impar (si F0 es par, a0 es impar y b1^2 ≡ 2 mod 4, imposible)
  have hF0_odd : F0 % 2 = 1 := by
    by_contra hF0_even
    have h2F0 : 2 ∣ F0 := by omega
    have ha0_odd : a0 % 2 = 1 := by
      by_contra ha0_even
      have h2a0 : 2 ∣ a0 := by omega
      have h2g : 2 ∣ Nat.gcd F0 a0 := Nat.dvd_gcd h2F0 h2a0
      rw [hcop_F0a0.gcd_eq_one] at h2g; omega
    have hF1_even : F1 % 2 = 0 := by
      have : (2 : ℤ) ∣ F1 := Int.natCast_dvd.mpr h2F0
      omega
    have ha1_odd : a1 % 2 = 1 := by
      have h1 : ¬ ((2 : ℤ) ∣ a1) := fun h => by
        have : 2 ∣ a0 := Int.natCast_dvd.mp h
        omega
      have : a1 % 2 ≠ 0 := fun h0 => h1 (Int.dvd_of_emod_eq_zero h0)
      omega
    have ha1_sq : a1 ^ 2 % 8 = 1 := int_sq_mod8_of_odd a1 ha1_odd
    have hF1_sq : F1 ^ 2 % 4 = 0 := by
      rcases Int.dvd_of_emod_eq_zero hF1_even with ⟨k, rfl⟩
      have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
      omega
    have hb1_mod4 : b1 ^ 2 % 4 = 2 := by
      rw [hb1_eq]; omega
    rcases int_sq_mod8_aux b1 with h0 | h1 | h4 <;> omega
  have hg0_odd : g0 % 2 = 1 := by
    have hF02 : F0 ^ 2 % 2 = 1 := by rw [Nat.pow_mod, hF0_odd]
    exact nat_odd_of_sq_odd (by omega)
  have hcop_g0F0 : Nat.Coprime g0 F0 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpg : p ∣ g0 := dvd_trans hpd (Nat.gcd_dvd_left g0 F0)
    have hpF : p ∣ F0 := dvd_trans hpd (Nat.gcd_dvd_right g0 F0)
    have hp_ne2 : p ≠ 2 := by
      intro h2; subst h2; obtain ⟨k, hk⟩ := hpF; omega
    have hp_16a2 : p ∣ 16 * a0 ^ 2 := by
      have : 16 * a0 ^ 2 = g0 ^ 2 - F0 ^ 2 := by omega
      rw [this]
      exact Nat.dvd_sub (dvd_pow hpg (by norm_num)) (dvd_pow hpF (by norm_num))
    have hp_not16 : ¬ (p ∣ 16) := by
      intro h16
      have h2 := hp.dvd_of_dvd_pow (by simpa using h16 : p ∣ 2 ^ 4)
      exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h2)
    have hpa0 : p ∣ a0 := hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hp_16a2).resolve_left hp_not16)
    have hpg2 : p ∣ Nat.gcd F0 a0 := Nat.dvd_gcd hpF hpa0
    rw [hcop_F0a0.gcd_eq_one] at hpg2
    exact hp.not_dvd_one hpg2
  obtain ⟨s, t, hs_pos, ht_odd, hcop_st, hsta0, _, hF0_z⟩ :=
    param_diff_sq_16 g0 F0 a0 hg0_odd hF0_odd hcop_g0F0 ha0_pos hg0_nat
  have hb1_quartic : b1 ^ 2 =
      (t : ℤ) ^ 4 - 42 * (s : ℤ) ^ 2 * (t : ℤ) ^ 2 + 16 * (s : ℤ) ^ 4 := by
    have hF1_sq : F1 ^ 2 = (F0 : ℤ) ^ 2 := by simp [F0]
    have ha1_sq : a1 ^ 2 = (a0 : ℤ) ^ 2 := by simp [a0]
    have ha0_z : (a0 : ℤ) = (s : ℤ) * (t : ℤ) := by exact_mod_cast hsta0.symm
    rw [hb1_eq, hF1_sq, ha1_sq, hF0_z, ha0_z]; ring
  exact no_solucion_cuartica_153 s t b1 hs_pos ht_odd hcop_st hb1_quartic

/-- Corolario explícito para la primera escala abierta `F = 841 = 29^2` en `m_G = 153`. -/
theorem no_solucion_F_841_en_153 (g b KA a : ℤ)
    (ha : a ≠ 0)
    (hg : g ^ 2 = 841 ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = 841 ^ 2 - 34 * a ^ 2)
    (_hKA : KA ^ 2 = 16 * 841 ^ 2 + 306 * a ^ 2) :
    False :=
  no_solucion_sistema153_universal g b 841 a ha hg hb

#print axioms no_solucion_F_841_en_153

end CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153
