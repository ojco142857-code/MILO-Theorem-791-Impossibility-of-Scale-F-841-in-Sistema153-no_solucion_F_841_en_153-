import Mathlib.Tactic
import Teorema791F841En153

namespace MILO.Teorema791

open CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153

/-!
# Teorema #791 de MILO (`no_solucion_F_841_en_153`) — Verificación ampliada

Contiene cinco motores estructurales y el Teorema Maestro para la primera escala abierta
`F = 841 = 29^2` en `m_G = 153` (`N_* = 25`, Sección `8.43`):

1. `identidades_y_cota_841`: identidades acopladas y cota arquimediana exacta `|a| ≤ 144`.
2. `obstruccion_local_168_y_prueba_independiente_841` y `cierre_local_arquimediano_168`:
   obstrucción local incondicional `168 ∣ a` (`8 ∣ a`, `3 ∣ a` sin hipótesis sobre `g`, `7 ∣ a`),
   que produce una **prueba completamente independiente sin descenso** para `F = 841` y para
   todo `F` con `2 ∤ F`, `3 ∤ F`, `7 ∤ F` y `|F| ≤ 979`.
3. `fortalecimiento_sin_hKA_841`: la tercera ecuación `hKA` es prescindible globalmente vía
   el descenso cuártico universal (`no_solucion_sistema153_universal`).
4. `escala_limite_local_y_familia_primos_841`: última escala prima cuadrada cerrada localmente
   (`F = 31^2 = 961`) y escalas superiores (`37^2 = 1369`, `41^2 = 1681`, `53^2 = 2809`,
   `73^2 = 5329`) cerradas por el descenso global.
5. `necesidad_hipotesis_y_testigos_841`: testigos explícitos que muestran la necesidad de
   `a ≠ 0` (`(841, 841, 3364, 0)`) y la resolubilidad individual de cada ecuación en `F = 841`
   (`(a, g) = (3045, 12209)`, `(a, b) = (28, 825)`, `(a, KA) = (40, 3436)`).
-/

/-! ### Motor 1: Identidades algebraicas y cota arquimediana exacta en `F = 841` -/

theorem identidades_y_cota_841 (g b KA a : ℤ)
    (hg : g ^ 2 = 841 ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = 841 ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * 841 ^ 2 + 306 * a ^ 2) :
    34 * a ^ 2 ≤ 707281 ∧
    |a| ≤ 144 ∧
    g ^ 2 + b ^ 2 = 1414562 - 18 * a ^ 2 ∧
    KA ^ 2 - 11316496 = 306 * a ^ 2 := by
  have hcota : 34 * a ^ 2 ≤ 841 ^ 2 := cota_34_a_sq_le_F_sq b 841 a hb
  have hcota_num : 34 * a ^ 2 ≤ 707281 := by norm_num at hcota; exact hcota
  have ha_le : |a| ≤ 144 := by
    have hsq : |a| ^ 2 = a ^ 2 := sq_abs a
    nlinarith [abs_nonneg a]
  have hgb : g ^ 2 + b ^ 2 = 1414562 - 18 * a ^ 2 := by
    have h := identidad_g2_mas_b2_en_153 g b 841 a hg hb
    linarith
  have hKA_id : KA ^ 2 - 11316496 = 306 * a ^ 2 := by
    have h := identidad_KA2_menos_16F2_en_153 KA 841 a hKA
    linarith
  exact ⟨hcota_num, ha_le, hgb, hKA_id⟩

/-! ### Motor 2: Obstrucción local incondicional `168 ∣ a` y prueba independiente sin descenso -/

theorem tres_dvd_a_incondicional_en_153 (g F a : ℤ)
    (hF : ¬ (3 : ℤ) ∣ F)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2) :
    (3 : ℤ) ∣ a := by
  have hm := congrArg (fun z : ℤ => (z : ZMod 3)) hg
  push_cast at hm
  have hF0 : (F : ZMod 3) ≠ 0 := fun h => hF ((ZMod.intCast_zmod_eq_zero_iff_dvd F 3).mp h)
  have aux : ∀ x y z : ZMod 3, y ≠ 0 → x ^ 2 = y ^ 2 + 16 * z ^ 2 → z = 0 := by decide
  have ha0 : (a : ZMod 3) = 0 := aux (g : ZMod 3) (F : ZMod 3) (a : ZMod 3) hF0 hm
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd a 3).mp ha0

theorem ciento_sesenta_y_ocho_dvd_a_en_153 (g b KA F a : ℤ)
    (hF2 : F % 2 = 1)
    (hF3 : ¬ (3 : ℤ) ∣ F)
    (hF7 : ¬ (7 : ℤ) ∣ F)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    (168 : ℤ) ∣ a ∧ (4 : ℤ) ∣ KA := by
  have ⟨h8a, h4KA⟩ := ocho_dvd_a_y_cuatro_dvd_KA_en_153 b F a KA hF2 hb hKA
  have h3a : (3 : ℤ) ∣ a := tres_dvd_a_incondicional_en_153 g F a hF3 hg
  have h7a : (7 : ℤ) ∣ a := siete_dvd_a_en_153 g b KA F a hF7 hg hb hKA
  have h24a : (24 : ℤ) ∣ a := by
    have hcop : IsCoprime (8 : ℤ) 3 := ⟨-1, 3, by norm_num⟩
    simpa using hcop.mul_dvd h8a h3a
  have h168a : (168 : ℤ) ∣ a := by
    have hcop : IsCoprime (24 : ℤ) 7 := ⟨-2, 7, by norm_num⟩
    simpa using hcop.mul_dvd h24a h7a
  exact ⟨h168a, h4KA⟩

/-- Cierre puramente local-arquimediano (sin descenso cuártico) para todo `F` con
    `gcd(F, 42) = 1` y `|F| ≤ 979` (`F^2 < 34 * 168^2 = 959616`). -/
theorem cierre_local_arquimediano_168 (g b KA F a : ℤ)
    (hF2 : F % 2 = 1)
    (hF3 : ¬ (3 : ℤ) ∣ F)
    (hF7 : ¬ (7 : ℤ) ∣ F)
    (hF_bound : F ^ 2 < 959616)
    (ha : a ≠ 0)
    (hg : g ^ 2 = F ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = F ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2) :
    False := by
  have ⟨h168a, _⟩ := ciento_sesenta_y_ocho_dvd_a_en_153 g b KA F a hF2 hF3 hF7 hg hb hKA
  rcases h168a with ⟨k, rfl⟩
  have hk0 : k ≠ 0 := by intro hk; subst hk; exact ha rfl
  have hk2 : 1 ≤ k ^ 2 := by
    rcases lt_or_gt_of_ne hk0 with h | h <;> nlinarith
  have hcota : 34 * (168 * k) ^ 2 ≤ F ^ 2 := cota_34_a_sq_le_F_sq b F (168 * k) hb
  nlinarith

/-- Prueba completamente independiente del Teorema `#791` sin invocar descenso infinito. -/
theorem obstruccion_local_168_y_prueba_independiente_841 (g b KA a : ℤ)
    (ha : a ≠ 0)
    (hg : g ^ 2 = 841 ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = 841 ^ 2 - 34 * a ^ 2)
    (hKA : KA ^ 2 = 16 * 841 ^ 2 + 306 * a ^ 2) :
    False :=
  cierre_local_arquimediano_168 g b KA 841 a
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hg hb hKA

/-! ### Motor 3: Fortalecimiento sin `hKA` (alcance global del descenso cuártico) -/

theorem fortalecimiento_sin_hKA_841 (g b a : ℤ)
    (ha : a ≠ 0)
    (hg : g ^ 2 = 841 ^ 2 + 16 * a ^ 2)
    (hb : b ^ 2 = 841 ^ 2 - 34 * a ^ 2) :
    False :=
  no_solucion_sistema153_universal g b 841 a ha hg hb

/-! ### Motor 4: Frontera local (`F = 31^2 = 961`) y escalas primas cuadradas superiores -/

theorem escala_limite_local_y_familia_primos_841 :
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 961 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 961 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 961 ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 1369 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 1369 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 1369 ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 1681 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 1681 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 1681 ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 2809 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 2809 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 2809 ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 5329 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 5329 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 5329 ^ 2 + 306 * a ^ 2 → False) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g b KA a ha hg hb hKA
    exact cierre_local_arquimediano_168 g b KA 961 a
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) ha hg hb hKA
  · intro g b _ a ha hg hb _; exact no_solucion_sistema153_universal g b 1369 a ha hg hb
  · intro g b _ a ha hg hb _; exact no_solucion_sistema153_universal g b 1681 a ha hg hb
  · intro g b _ a ha hg hb _; exact no_solucion_sistema153_universal g b 2809 a ha hg hb
  · intro g b _ a ha hg hb _; exact no_solucion_sistema153_universal g b 5329 a ha hg hb

/-! ### Motor 5: Necesidad de hipótesis y testigos exactos en `F = 841 = 29^2` -/

theorem necesidad_hipotesis_y_testigos_841 :
    (∃ g b KA : ℤ,
      g ^ 2 = 841 ^ 2 + 16 * (0 : ℤ) ^ 2 ∧
      b ^ 2 = 841 ^ 2 - 34 * (0 : ℤ) ^ 2 ∧
      KA ^ 2 = 16 * 841 ^ 2 + 306 * (0 : ℤ) ^ 2) ∧
    (∃ g a : ℤ, a ≠ 0 ∧ g ^ 2 = 841 ^ 2 + 16 * a ^ 2) ∧
    (∃ b a : ℤ, a ≠ 0 ∧ b ^ 2 = 841 ^ 2 - 34 * a ^ 2) ∧
    (∃ KA a : ℤ, a ≠ 0 ∧ KA ^ 2 = 16 * 841 ^ 2 + 306 * a ^ 2) := by
  refine ⟨⟨841, 841, 3364, by norm_num, by norm_num, by norm_num⟩,
          ⟨12209, 3045, by norm_num, by norm_num⟩,
          ⟨825, 28, by norm_num, by norm_num⟩,
          ⟨3436, 40, by norm_num, by norm_num⟩⟩

/-! ### Teorema Maestro del paquete #791 -/

theorem teorema_791_maestro :
    (∀ g b KA a : ℤ, a ≠ 0 →
      g ^ 2 = 841 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 841 ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * 841 ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b KA F a : ℤ,
      F % 2 = 1 → ¬ (3 : ℤ) ∣ F → ¬ (7 : ℤ) ∣ F → F ^ 2 < 959616 → a ≠ 0 →
      g ^ 2 = F ^ 2 + 16 * a ^ 2 →
      b ^ 2 = F ^ 2 - 34 * a ^ 2 →
      KA ^ 2 = 16 * F ^ 2 + 306 * a ^ 2 → False) ∧
    (∀ g b a : ℤ, a ≠ 0 →
      g ^ 2 = 841 ^ 2 + 16 * a ^ 2 →
      b ^ 2 = 841 ^ 2 - 34 * a ^ 2 → False) ∧
    (∃ g b KA : ℤ,
      g ^ 2 = 841 ^ 2 + 16 * (0 : ℤ) ^ 2 ∧
      b ^ 2 = 841 ^ 2 - 34 * (0 : ℤ) ^ 2 ∧
      KA ^ 2 = 16 * 841 ^ 2 + 306 * (0 : ℤ) ^ 2) :=
  ⟨no_solucion_F_841_en_153,
   cierre_local_arquimediano_168,
   fortalecimiento_sin_hKA_841,
   necesidad_hipotesis_y_testigos_841.1⟩

#print axioms no_solucion_F_841_en_153
#print axioms identidades_y_cota_841
#print axioms tres_dvd_a_incondicional_en_153
#print axioms ciento_sesenta_y_ocho_dvd_a_en_153
#print axioms cierre_local_arquimediano_168
#print axioms obstruccion_local_168_y_prueba_independiente_841
#print axioms fortalecimiento_sin_hKA_841
#print axioms escala_limite_local_y_familia_primos_841
#print axioms necesidad_hipotesis_y_testigos_841
#print axioms teorema_791_maestro

end MILO.Teorema791
