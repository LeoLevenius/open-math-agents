import Mathlib

/-!
# Cramér–Lundberg asymptotics for the survival probability of a compound Poisson process with drift

Source: https://mathoverflow.net/questions/279167 (21 August 2017)
Credit: @LeoLevenius

The setting of the question. `Y_t = a + ∑_{n=1}^{N_t} X_n`, where the jumps `X_1, X_2, …` are i.i.d. with a
density `f` and positive mean, `a ≥ 0` is the starting level, and `N_t` is an independent Poisson process of
rate `λ`. The survival probability is `S(a) = P(Y_t ≥ 0 for all t | a)`. The asker notes that this is close
to the Cramér–Lundberg risk model `a + c t − ∑ X̃_n` (whose ruin probability `1 − S(a)` has known
asymptotics), suggests writing `X_n = c T_n − X̃_n` with `T_n` the exponential inter-arrival times, and
concludes: "But I would expect the same asymptotic. Any comment about this would be appreciated." In an
edit the asker adds that `f` may be any distribution, mainly a finite combination of point masses at `±c_i`.
The question has no answer on MathOverflow (checked 2 December 2026).

This statement formalizes ONE precise reading of the question, namely the claim the asker expects: the ruin
probability `1 − S(a)` has the Cramér–Lundberg exponential asymptotics `1 − S(a) ~ C e^{-R a}` as `a → ∞`,
where `R > 0` is the Lundberg (adjustment) coefficient of the jump law, i.e. `E[e^{-R X}] = 1`. The other
parts of the post (the exact renewal equation for `S`, the comparison with the cited paper, the first moment
of the cdf in `a`) are NOT addressed here.

Prior work (to my knowledge the fact is classical; what is new is the machine-checked statement): Cramér's
estimate for the ruin probability of a random walk with positive drift, under the Cramér condition and a
non-lattice jump law, as in Feller, *An Introduction to Probability Theory and its Applications*, vol. 2,
ch. XI, and Asmussen–Albrecher, *Ruin Probabilities*. It is proved by the renewal theorem.

Modelling choices:
* The Poisson process is built from its jump times: `T 1, T 2, …` are i.i.d. exponential with rate `lam`,
  `N t = #{n ≥ 1 : T 1 + … + T n ≤ t}`, and the `T`'s and `X`'s are all independent (the family `T` and the
  family `X` are each i.i.d., and the two families are independent of each other).
* `Y_t = a + ∑_{n=1}^{N t} X n`; survival at level `a` is the event `∀ t ≥ 0, 0 ≤ Y_t`, and the ruin
  probability is the probability of its complement. The sequences are indexed by `ℕ`; the index `0` is unused
  and is included in the i.i.d. assumptions, which is harmless.
* The jump law `μ` is an arbitrary probability measure on `ℝ` (not only one with a density), with:
  - positive mean (`∫ x dμ > 0`, in particular `x` is integrable);
  - the Cramér condition at `R > 0`: `∫ e^{-R x} dμ = 1`, with `e^{-R x}` and `x e^{-R x}` integrable
    (the last one is the usual finiteness of the derivative of the moment generating function at `R`);
  - non-lattice: `μ` is not carried by any set `{b + k d : k ∈ ℤ}` with `d > 0`. For a lattice law, as in
    the asker's edit with point masses, `e^{R a}(1 − S(a))` oscillates in `a` and has no limit, so the
    lattice case is excluded on purpose.
* The conclusion is that `e^{R a}(1 − S(a))` converges, as `a → ∞`, to a positive finite constant.
-/

namespace OMA.S_mo_279167

open MeasureTheory ProbabilityTheory Filter Topology

/-- **MathOverflow 279167.** For a compound Poisson process with i.i.d. jumps of positive mean, satisfying
the Cramér condition at `R` and non-lattice, the ruin probability is asymptotic to `C e^{-R a}` with
`0 < C < ∞`, as in the Cramér–Lundberg model. -/
theorem main :
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (T X : ℕ → Ω → ℝ) (lam R : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ],
      0 < lam → 0 < R →
      (∀ n, Measurable (T n)) → (∀ n, Measurable (X n)) →
      iIndepFun T P → iIndepFun X P →
      IndepFun (fun ω n => T n ω) (fun ω n => X n ω) P →
      (∀ n, P.map (T n) = expMeasure lam) →
      (∀ n, P.map (X n) = μ) →
      Integrable (fun x : ℝ => x) μ → 0 < ∫ x, x ∂μ →
      Integrable (fun x : ℝ => Real.exp (-R * x)) μ → ∫ x, Real.exp (-R * x) ∂μ = 1 →
      Integrable (fun x : ℝ => x * Real.exp (-R * x)) μ →
      (∀ b d : ℝ, 0 < d → μ {x | ∃ k : ℤ, x = b + k * d} < 1) →
      ∃ C : ℝ, 0 < C ∧
        Tendsto (fun a : ℝ => Real.exp (R * a) *
            (P {ω | ∃ t : ℝ, 0 ≤ t ∧
              a + ∑ n ∈ Finset.Icc 1 {m : ℕ | 1 ≤ m ∧ ∑ k ∈ Finset.Icc 1 m, T k ω ≤ t}.ncard,
                X n ω < 0}).toReal)
          atTop (𝓝 C) := by
  sorry

end OMA.S_mo_279167
