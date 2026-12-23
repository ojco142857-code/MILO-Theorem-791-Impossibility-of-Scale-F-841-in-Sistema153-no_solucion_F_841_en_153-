# Teorema #791 de MILO — Imposibilidad de la Primera Escala Abierta $F = 841 = 29^2$ en $m_G = 153$ (`no_solucion_F_841_en_153`)

**Proyecto:** MILO — Cuadrados Mágicos de Cuadrados $3 \times 3$ (Nivel Triprimo $N_3$, Sección `8.43`)  
**Autor:** Guillermo Antonio Rojas Avilés — Honda, Tolima, Colombia ([https://cuadradosmagicos3x3.com/](https://cuadradosmagicos3x3.com/))  
**Identificador Lean 4:** `CuadradosMagicos3x3.Nivel3.Seccion8_43.Sistema153.no_solucion_F_841_en_153`  
**Fuente en el proyecto:** `FORMAL_N3/Sistema153_8_43.lean` (líneas 1249–1255)  
**Verificación formal:** Lean `4.36.0` + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy `1.14.0` (`ALL_OK`).

---

## Español

### Enunciado del Teorema #791

No existen enteros $g, b, K_A, a \in \mathbb{Z}$ con $a \neq 0$ tales que se cumplan simultáneamente:

$$g^2 = 841^2 + 16a^2, \qquad b^2 = 841^2 - 34a^2, \qquad K_A^2 = 16 \cdot 841^2 + 306a^2.$$

### Qué demuestra y qué motores adicionales certifica este paquete

1. **Motor 1 (`identidades_y_cota_841`):** Identidades exactas $g^2 + b^2 = 1\,414\,562 - 18a^2$, $K_A^2 - 11\,316\,496 = 306a^2$ y cota arquimediana óptima $|a| \le 144$.
2. **Motor 2 (`tres_dvd_a_incondicional_en_153`, `ciento_sesenta_y_ocho_dvd_a_en_153`, `cierre_local_arquimediano_168`, `obstruccion_local_168_y_prueba_independiente_841`):** Obstrucción local incondicional $168 \mid a$ ($\operatorname{mcm}(8,3,7) = 168$) y $4 \mid K_A$, que entrega una **segunda demostración completamente independiente sin descenso** para $F = 841$ ($34 \cdot 168^2 = 959\,616 > 707\,281 = 841^2$) y cierra simultáneamente todo $F \in \mathbb{Z}$ con $\gcd(F, 42) = 1$ y $|F| \le 979$.
3. **Motor 3 (`fortalecimiento_sin_hKA_841`):** Demuestra mediante el descenso infinito cuártico de Fermat (Teorema `#790`) que la tercera ecuación en $K_A$ es prescindible globalmente en $F = 841$.
4. **Motor 4 (`escala_limite_local_y_familia_primos_841`):** Caracteriza la frontera entre el cierre local ($F = 31^2 = 961$, último cuadrado primo cubierto por $168 \mid a$) y las escalas superiores ($37^2 = 1369$, $41^2 = 1681$, $53^2 = 2809$, $73^2 = 5329$) cerradas por el descenso cuártico.
5. **Motor 5 (`necesidad_hipotesis_y_testigos_841`):** Cuatro testigos exactos en $F = 841$: solución trivial $(841, 841, 3364, 0)$ al omitir $a \neq 0$, y soluciones individuales $(a, g) = (3045, 12209)$, $(a, b) = (28, 825)$ y $(a, K_A) = (40, 3436)$.

### Delimitación honesta del alcance

Este resultado cierra incondicionalmente la primera escala abierta $F = 841 = 29^2$ (y el rango local $|F| \le 979$ con $\gcd(F,42)=1$) dentro del sistema acoplado $m_G = 153$ de $N_* = 25$. No cierra por sí solo la totalidad del nivel triprimo $N_3$ ni resuelve el problema global $9/9$ para centros con $\omega(E) \ge 4$.

---

## English

### Statement of Theorem #791

There exist no integers $g, b, K_A, a \in \mathbb{Z}$ with $a \neq 0$ simultaneously satisfying:

$$g^2 = 841^2 + 16a^2, \qquad b^2 = 841^2 - 34a^2, \qquad K_A^2 = 16 \cdot 841^2 + 306a^2.$$

### Highlights and Certified Structural Engines

- **Two independent formal proofs:** (1) global Fermat quartic descent via `no_solucion_sistema153_universal` (which does not even need the $K_A$ equation), and (2) a purely elementary local-Archimedean proof (`8 ∣ a`, unconditional `3 ∣ a`, `7 ∣ a` $\implies 168 \mid a \implies 34a^2 \ge 959\,616 > 707\,281 = 841^2$), which simultaneously closes every $|F| \le 979$ with $\gcd(F, 42) = 1$.
- **Exact boundary and necessity witnesses:** $F = 31^2 = 961$ is the last prime square closed by the local $168 \mid a$ criterion; higher prime squares ($37^2, 41^2, 53^2, 73^2$) are closed via the global quartic descent. Exact witnesses $(841, 841, 3364, 0)$, $(a,g)=(3045,12209)$, $(a,b)=(28,825)$, and $(a,K_A)=(40,3436)$ prove sharpness of the hypotheses at $F = 841$.
- **Honest scope:** Closes the first open scale $F = 841 = 29^2$ in $m_G = 153$ ($N_* = 25$); it does not by itself close all of $N_3$ or the general $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_791.pdf` / `Articulo_Cientifico_Teorema_791.tex`
2. `Demostracion_Completa_Teorema_791.pdf` / `Demostracion_Completa_Teorema_791.tex`
3. `README.md`
4. `Teorema791F841En153.lean` (extracto fiel y autocontenido del Teorema `#791`)
5. `Teorema791F841En153Verificado.lean` (Motores 1–5 + `teorema_791_maestro` + `#print axioms`)
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`, `lake-manifest.json`, `lean-toolchain`
