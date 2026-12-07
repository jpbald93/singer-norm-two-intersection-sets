#!/bin/bash
# Planted defects: each must be rejected by gate.sh, and the real tree must stay byte-identical.
set -u
cd "$(dirname "$0")/.." || exit 1
export PATH="$HOME/.elan/bin:$PATH"
SRC=SingerNorm/Basic.lean
SRC2=SingerNorm/Singer.lean
SRC3=SingerNorm/HasseDavenport.lean
SRC4=SingerNorm/Trace.lean
SRC5=SingerNorm/Fourier.lean
SRC6=SingerNorm/Instantiation.lean
SRC7=SingerNorm/Coefficients.lean
SRC8=SingerNorm/GaussIdentity.lean
SRC9=SingerNorm/TransportLine.lean
SRC10=SingerNorm/TransportGeneral.lean
SRC11=SingerNorm/Congruence.lean
SRC12=SingerNorm/Padic.lean
SRC13=SingerNorm/ValuationZN.lean
SRC14=SingerNorm/DedekindStep.lean
SRC15=SingerNorm/Lemma14.lean
SRC16=SingerNorm/HasseDavenportEven.lean
cp "$SRC" /tmp/tamper_orig.lean
cp "$SRC2" /tmp/tamper_orig2.lean
cp "$SRC3" /tmp/tamper_orig3.lean
cp "$SRC4" /tmp/tamper_orig4.lean
cp "$SRC5" /tmp/tamper_orig5.lean
cp "$SRC6" /tmp/tamper_orig6.lean
cp "$SRC7" /tmp/tamper_orig7.lean
cp "$SRC8" /tmp/tamper_orig8.lean
cp "$SRC9" /tmp/tamper_orig9.lean
cp "$SRC10" /tmp/tamper_orig10.lean
cp "$SRC11" /tmp/tamper_orig11.lean
cp "$SRC12" /tmp/tamper_orig12.lean
cp "$SRC13" /tmp/tamper_orig13.lean
cp "$SRC14" /tmp/tamper_orig14.lean
cp "$SRC15" /tmp/tamper_orig15.lean
cp "$SRC16" /tmp/tamper_orig16.lean
before=$(sha256sum "$SRC" | cut -d' ' -f1)
before2=$(sha256sum "$SRC2" | cut -d' ' -f1)
before3=$(sha256sum "$SRC3" | cut -d' ' -f1)
before4=$(sha256sum "$SRC4" | cut -d' ' -f1)
before5=$(sha256sum "$SRC5" | cut -d' ' -f1)
before6=$(sha256sum "$SRC6" | cut -d' ' -f1)
before7=$(sha256sum "$SRC7" | cut -d' ' -f1)
before8=$(sha256sum "$SRC8" | cut -d' ' -f1)
before9=$(sha256sum "$SRC9" | cut -d' ' -f1)
before10=$(sha256sum "$SRC10" | cut -d' ' -f1)
before11=$(sha256sum "$SRC11" | cut -d' ' -f1)
before12=$(sha256sum "$SRC12" | cut -d' ' -f1)
before13=$(sha256sum "$SRC13" | cut -d' ' -f1)
before14=$(sha256sum "$SRC14" | cut -d' ' -f1)
before15=$(sha256sum "$SRC15" | cut -d' ' -f1)
before16=$(sha256sum "$SRC16" | cut -d' ' -f1)
pass=0; fail=0
try() { # name, file, sed-expression
  cp /tmp/tamper_orig.lean "$SRC"
  cp /tmp/tamper_orig2.lean "$SRC2"
  cp /tmp/tamper_orig3.lean "$SRC3"
  cp /tmp/tamper_orig4.lean "$SRC4"
  cp /tmp/tamper_orig5.lean "$SRC5"
  cp /tmp/tamper_orig6.lean "$SRC6"
  cp /tmp/tamper_orig7.lean "$SRC7"
  cp /tmp/tamper_orig8.lean "$SRC8"
  cp /tmp/tamper_orig9.lean "$SRC9"
  cp /tmp/tamper_orig10.lean "$SRC10"
  cp /tmp/tamper_orig11.lean "$SRC11"
  cp /tmp/tamper_orig12.lean "$SRC12"
  cp /tmp/tamper_orig13.lean "$SRC13"
  cp /tmp/tamper_orig14.lean "$SRC14"
  cp /tmp/tamper_orig15.lean "$SRC15"
  cp /tmp/tamper_orig16.lean "$SRC16"
  sed -i "$3" "$2"
  if ./gate.sh >/dev/null 2>&1; then echo "MISS: $1 accepted"; fail=$((fail+1)); else echo "rejected: $1"; pass=$((pass+1)); fi
}
cp /tmp/tamper_orig.lean "$SRC"
cp /tmp/tamper_orig2.lean "$SRC2"
cp /tmp/tamper_orig3.lean "$SRC3"
cp /tmp/tamper_orig4.lean "$SRC4"
# 49. a false telescoping identity in the even-case trace
try "wrong telescope" "$SRC16" 's/= w + w \^ (2 \^ n) := by/= w + w ^ (2 ^ n + 1) := by/'
# 50. a wrong fibre size for d |-> d^2 + d
try "wrong AS fibre size" "$SRC16" 's/= if c ∈ HF (n := n) (E := E) then 2 else 0 := by/= if c ∈ HF (n := n) (E := E) then 3 else 0 := by/'
# 51. the wrong sign in T at an element of absolute trace one
try "wrong sign (T off HF)" "$SRC16" 's/Tsum χ e₀ = - Tsum χ 0 := by/Tsum χ e₀ = Tsum χ 0 := by/'
# 52. a dropped hypothesis in the even-case trace-fibre sum
try "dropped hypothesis (sum_E)" "$SRC16" 's/(u : ↥(Ksub 2 n E)) (hu : u ≠ 0) :/(u : ↥(Ksub 2 n E)) :/'
# 53. the wrong sign in the even-case Hasse--Davenport
try "wrong sign (even assembly)" "$SRC16" 's/= - (∑ y : ↥(Ksub 2 n E), χ y \* ψ y) \^ 2 := by/= (∑ y : ↥(Ksub 2 n E), χ y * ψ y) ^ 2 := by/'
# 1. a hole
try "sorry" "$SRC" 's/^  rw \[h4\]$/  sorry/'
# 2. an axiom
try "axiom" "$SRC" 's/^namespace SingerNorm$/axiom cheat : False\nnamespace SingerNorm/'
# 3. a native decision procedure
try "native_decide" "$SRC" 's/^  rw \[h4\]$/  native_decide/'
# 4. a false statement (the norm exponent)
try "wrong norm exponent" "$SRC" 's/powMonoidHom (s ^ 3 + 1)/powMonoidHom (s ^ 3 + 2)/'
# 5. a dropped hypothesis in a REQUIRED declaration
try "dropped hypothesis" "$SRC" 's/(hs : 1 ≤ s) (hcard/(hcard/'
# 6. a wrong trace exponent in the Singer lemma
try "wrong trace exponent" "$SRC2" 's/x \^ (p \^ (2 \* n))/x ^ (p ^ (3 * n))/'
# 7. a false conclusion in the Singer lemma (the normalising factor)
try "wrong Singer factor" "$SRC2" 's|(((p \^ n : ℕ) : ℂ)) \* gauss χ ψ|(((p ^ n : ℕ) : ℂ)) ^ 2 * gauss χ ψ|'
# 8. a wrong norm exponent in the extension model
try "wrong norm exponent (extension)" "$SRC3" 's/x \^ (p \^ n + 1)$/x ^ (p ^ n)/'
# 9. the wrong sign in the (Tr, N) fibre count
try "wrong fibre-count sign" "$SRC3" 's/= 1 - quadraticChar/= 1 + quadraticChar/'
# 10. the wrong discriminant in the fibre count
try "wrong fibre-count discriminant" "$SRC3" 's/(u \^ 2 - 4 \* t) := by/(u ^ 2 - 2 * t) := by/'
# 11. a dropped hypothesis in the fibre count
try "dropped hypothesis (fibre count)" "$SRC3" 's/(hcard : Nat.card E = (p \^ n) \^ 2) (u t : ↥(Ksub p n E)) :/(u t : ↥(Ksub p n E)) :/'
# 12. a dropped hypothesis in the assembly
try "dropped hypothesis (assembly)" "$SRC3" 's/(χ : MulChar ↥(Ksub p n E) ℂ) (hχ : χ ≠ 1) (ψ/(χ : MulChar ↥(Ksub p n E) ℂ) (ψ/'
# 13. the wrong sign in Hasse--Davenport
try "wrong sign (assembly)" "$SRC3" 's/= - (∑ y : ↥(Ksub p n E), χ y \* ψ y) \^ 2 := by/= (∑ y : ↥(Ksub p n E), χ y * ψ y) ^ 2 := by/'
# 14. a wrong subfield size in the generalised Singer lemma
try "wrong subfield size" "$SRC2" 's/Nat.card (Kset p n E) = p \^ n := by/Nat.card (Kset p n E) = p ^ (n + 1) := by/'
# 15. a wrong weight in the level-set identity
try "wrong weight (level-set)" "$SRC3" 's/((s.filter (fun a => g a = b)).card : ℂ) \* w b := by/((s.filter (fun a => g a = b)).card : ℂ) * w b * w b := by/'
# 23. the fibre count summed over the wrong set
try "wrong fibre set" "$SRC6" 's/        = ∑ g ∈ S.filter (fun g => nuBar (E := E) s g = a), ψ (nuBar (E := E) s g) := by/        = ∑ g ∈ S.filter (fun g => nuBar (E := E) s g = a \* a), ψ (nuBar (E := E) s g) := by/'
# 24. the inversion stated with the wrong augmentation
try "wrong augmentation" "$SRC6" 's/    (h1 : ∑ a, f a = ∑ a, g a) : f = g :=/    (h1 : ∑ a, f a = 2 \* ∑ a, g a) : f = g :=/'
# 21. a wrong total in the Fourier comparison
try "wrong total (Fourier)" "$SRC5" 's/    (h1 : ∑ a, f a = ∑ a, g a) : f = g := by/    (h1 : ∑ a, f a = 2 * ∑ a, g a) : f = g := by/'
# 22. the second orthogonality stated for a = 1
try "wrong orthogonality point" "$SRC5" 's/theorem sum_char_eq_zero {a : A} (ha : a ≠ 1)/theorem sum_char_eq_zero {a : A} (ha : a ≠ a)/'
# 16. a dropped hypothesis in the trace-zero count
try "dropped hypothesis (trace-zero count)" "$SRC4" 's/^theorem card_ker_tr3 (hcard : Nat.card E = p \^ (3 \* n)) :/theorem card_ker_tr3 :/'
# 17. a wrong trace-zero count
try "wrong trace-zero count" "$SRC4" 's/^    Nat.card {x : E \/\/ tr3 p n x = 0} = (p \^ n) \^ 2 := by$/    Nat.card {x : E \/\/ tr3 p n x = 0} = (p ^ n) ^ 3 := by/'
# 18. a wrong count at the `l1` level
try "wrong count (l1 level)" "$SRC4" 's/Nat.card {x : E \/\/ tr3 p (2 \* m) x = 0} = (p \^ m) \^ 4 := by/Nat.card {x : E \/\/ tr3 p (2 * m) x = 0} = (p ^ m) ^ 5 := by/'
# 19. a wrong orbit count for F_q^* on the trace-zero units
try "wrong orbit count" "$SRC4" 's/      p \^ n + 1 := by/      p ^ n + 2 := by/'
# 20. the action trivialised (multiplication replaced by the identity)
try "trivial action" "$SRC4" 's/fun h u => ⟨h.1 \* u.1, by/fun h u => ⟨u.1, by/'
# 25. the wrong sign in the coefficient element
try "wrong sign (coefficient)" "$SRC7" 's/^  fun a => 2 - prodCoeff B a$/  fun a => 2 + prodCoeff B a/'
# 26. the wrong sign in the character values of 2A - B.B
try "wrong sign (character values)" "$SRC7" 's/= - (∑ y ∈ B, ψ y) \^ 2 := by/= (∑ y ∈ B, ψ y) ^ 2 := by/'
# 27. a wrong count for the line B
try "wrong count (line B)" "$SRC7" 's/(lineB p m K).card = p \^ m + 1 := by/(lineB p m K).card = p ^ m + 2 := by/'

# 28. a wrong size for the fixed field F_{s^3}
try "wrong fixed-field size" "$SRC8" 's/    Nat.card (Ksub p (3 \* m) E) = p \^ (3 \* m) := by/    Nat.card (Ksub p (3 * m) E) = p ^ (3 * m + 1) := by/'
# 29. a wrong augmentation in the transported coefficient function
try "wrong augmentation (transport)" "$SRC9" 's/((p \^ (2 \* m) : ℕ) : ℤ) + 1/((p ^ (2 * m) : ℕ) : ℤ) + 2/'
# 30. the wrong sign in the transported character sums
try "wrong sign (transport)" "$SRC9" 's/      = - (∑ y ∈ lineB p m ↥(Ksub p (3 \* m) E), ψ y) \^ 2 := by/      = (∑ y ∈ lineB p m ↥(Ksub p (3 * m) E), ψ y) ^ 2 := by/'
# 31. the shift in the wrong direction
try "wrong shift direction" "$SRC10" 's/^  fun a => f (g⁻¹ \* a)$/  fun a => f (g * a)/'
# 32. the wrong character factor of a shift
try "wrong shift character factor" "$SRC10" 's/ψ a = ψ g \* ∑ a, (f a : ℂ) \* ψ a := by/ψ a = ψ g ^ 2 * ∑ a, (f a : ℂ) * ψ a := by/'
# 33. a dropped hypothesis in the general line
try "dropped hypothesis (general line)" "$SRC10" 's/^theorem transCoeffMul_eq_mulShift_twoAminusBB (hcard : Nat.card E = p \^ (6 \* m)) (hp2 : p ≠ 2)$/theorem transCoeffMul_eq_mulShift_twoAminusBB (hcard : Nat.card E = p ^ (6 * m))/'
# 34. the wrong product in the group ring
try "wrong group-ring product" "$SRC11" 's/^  fun a => ∑ b, f b \* g (b⁻¹ \* a)$/  fun a => ∑ b, f b * g (a * b)/'
# 35. a dropped hypothesis in the final congruence step
try "dropped hypothesis (congruence)" "$SRC11" 's/ (hfm : f ≤ m)$//'
# 36. the congruence step concluding at the wrong modulus
try "wrong modulus (congruence)" "$SRC11" 's/    ∀ a, ((T a : ℤ) : ZMod (p \^ f)) = (((∑ b, S b : ℤ)) : ZMod (p \^ f)) := by/    ∀ a, ((T a : ℤ) : ZMod (p \^ (f + 1))) = (((∑ b, S b : ℤ)) : ZMod (p \^ f)) := by/'
# 37. the wrong ceiling in the p-adic step
try "wrong ceiling (padic)" "$SRC12" 's|≥ (j + 1) / 2 := by|≥ (j + 3) / 2 := by|'
# 38. a false statement about p dividing N
try "false p | N" "$SRC12" 's/¬ p ∣ p \^ (2 \* m) + p \^ m + 1 := by/¬ p ∣ p ^ (2 * m) + p ^ m := by/'
# 39. a strengthened hypothesis in the divisibility form
try "wrong exponent bound (ceil)" "$SRC12" 's|: (j + 1) / 2 ≤ m := by|: (j + 3) / 2 ≤ m := by|'
# 40. the valuation of a product with the wrong sign
try "wrong sign (valuation product)" "$SRC13" 's/= heightOneVal K v r + heightOneVal K v s := by/= heightOneVal K v r - heightOneVal K v s := by/'
# 41. separability claimed for p | N
try "separability at p | N" "$SRC13" 's/(hN : ¬ p ∣ N)/(hN : p ∣ N)/'
# 42. the wrong ceiling in the Dedekind form
try "wrong valuation bound" "$SRC13" 's|: 0 ≤ heightOneVal K v r :=|: 1 ≤ heightOneVal K v r :=|'

cp /tmp/tamper_orig.lean "$SRC"
cp /tmp/tamper_orig2.lean "$SRC2"
cp /tmp/tamper_orig3.lean "$SRC3"
cp /tmp/tamper_orig4.lean "$SRC4"
cp /tmp/tamper_orig5.lean "$SRC5"
cp /tmp/tamper_orig6.lean "$SRC6"
cp /tmp/tamper_orig7.lean "$SRC7"
cp /tmp/tamper_orig8.lean "$SRC8"
cp /tmp/tamper_orig9.lean "$SRC9"
cp /tmp/tamper_orig10.lean "$SRC10"
cp /tmp/tamper_orig11.lean "$SRC11"
cp /tmp/tamper_orig12.lean "$SRC12"
# 43. a factor of a squarefree polynomial with multiplicity two
try "wrong multiplicity" "$SRC14" 's|: multiplicity Q g = 1 := by|: multiplicity Q g = 2 := by|'
# 44. Dedekind's step claimed when p divides the exponent
try "step at p | exponent" "$SRC14" '0,/(hp : ¬ p ∣ RingOfIntegers.exponent θ)/s//(hp : p ∣ RingOfIntegers.exponent θ)/'
# 45. the valuation of p claimed to be 2
try "wrong value of p" "$SRC14" 's|heightOneVal K v (algebraMap ℤ (𝓞 K) (p : ℤ)) = 1 := by|heightOneVal K v (algebraMap ℤ (𝓞 K) (p : ℤ)) = 2 := by|'

cp /tmp/tamper_orig13.lean "$SRC13"
# 46. a counting sum off by one
try "wrong counting sum" "$SRC15" 's|∑ l ∈ PP.thru p, (PP.hit K l).card = K.card := by|∑ l ∈ PP.thru p, (PP.hit K l).card = K.card + 1 := by|'
# 47. the divisibility claimed for q + 1
try "wrong divisibility" "$SRC15" 's|(n - m) ∣ q := by|(n - m) ∣ q + 1 := by|'
# 48. the two parts of the split claimed to miss a line
try "split count off by one" "$SRC15" 's|+ ((PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n)).card = q + 1 := by|+ ((PP.thru p).filter (fun l => ¬ (PP.hit K l).card = n)).card = q := by|'

cp /tmp/tamper_orig14.lean "$SRC14"
cp /tmp/tamper_orig15.lean "$SRC15"
after=$(sha256sum "$SRC" | cut -d' ' -f1)
after2=$(sha256sum "$SRC2" | cut -d' ' -f1)
after3=$(sha256sum "$SRC3" | cut -d' ' -f1)
after4=$(sha256sum "$SRC4" | cut -d' ' -f1)
after5=$(sha256sum "$SRC5" | cut -d' ' -f1)
after6=$(sha256sum "$SRC6" | cut -d' ' -f1)
after7=$(sha256sum "$SRC7" | cut -d' ' -f1)
after8=$(sha256sum "$SRC8" | cut -d' ' -f1)
after9=$(sha256sum "$SRC9" | cut -d' ' -f1)
after10=$(sha256sum "$SRC10" | cut -d' ' -f1)
after11=$(sha256sum "$SRC11" | cut -d' ' -f1)
after12=$(sha256sum "$SRC12" | cut -d' ' -f1)
after13=$(sha256sum "$SRC13" | cut -d' ' -f1)
after14=$(sha256sum "$SRC14" | cut -d' ' -f1)
after15=$(sha256sum "$SRC15" | cut -d' ' -f1)
after16=$(sha256sum "$SRC16" | cut -d' ' -f1)
if [ "$before" = "$after" ] && [ "$before2" = "$after2" ] && [ "$before3" = "$after3" ] && [ "$before4" = "$after4" ] && [ "$before5" = "$after5" ] && [ "$before6" = "$after6" ] && [ "$before7" = "$after7" ] && [ "$before8" = "$after8" ] && [ "$before9" = "$after9" ] && [ "$before10" = "$after10" ] && [ "$before11" = "$after11" ] && [ "$before12" = "$after12" ] && [ "$before13" = "$after13" ] && [ "$before14" = "$after14" ] && [ "$before15" = "$after15" ] && [ "$before16" = "$after16" ]; then echo "real tree restored, byte-identical"; else echo "FAIL: tree changed"; fail=$((fail+1)); fi
echo "tamper: $pass rejected, $fail missed"
[ "$fail" -eq 0 ]
