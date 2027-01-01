import FastLDMI.Audit.Signed.Track
import FastLDMI.Audit.Signed.RunVal

/-! # The actual trip taken by the weighted one-source call -/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Polar Bundle Arbor Global TS2 TS2.Recursive
noncomputable section

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {x : Store (Space m) K} {b : ℤ} {L : Matrix (Space m) (Space m) K}
    {S : Chart (Nodes m) (Fin m) K} {Q : PairTable m K}
    {d : Axis (Space m)} {β : MM.Bank} {γ ε : ℝ} {N : ℕ}

omit [DecidableEq K] in
theorem initial_box (x : Store (Space m) K) (r : Space m → K) :
    Box (Launch.fresh x (Launch.start x.q) r).q (Launch.start x.q) := by
  intro i
  obtain ⟨h,k⟩ := Launch.beginning x.q
  change |Launch.reset x.q (Launch.start x.q) i| ≤ _
  unfold Launch.reset
  split
  · exact (abs_of_nonneg k).le
  exact (Activation.norm_le x.q i).trans h

theorem trajectory (a : Alt S.mat) (f : Arbor.Forest (plant S) All x L)
    (q : Localized Q) (v : Gliding.Flight.Fleet β ε γ) (e : d.len ≤ N)
    (α : Labels m → K) :
    let r := (Current.spool d Q α x).val
    let l := Launch.start x.q
    Activation.Journey (Launch.first S (Q *ᵥ α)) (Launch.main m) (Launch.gap l r.2)
      (Launch.fresh x l r.1) L (TS2.Launch.run d β x Q α).val := by
  let r := (Current.spool d Q α x).val
  let l := Launch.start x.q
  let y := Launch.fresh x l r.1
  have h : TS2.Current.Result S Q α L r := (Current.spool_ok d a f q α).1
  have k : Arbor.Forest (Launch.first S (Q *ᵥ α)) All y L := by
    unfold y
    rw [h.1]
    exact Launch.fresh_ok f a (Launch.beginning x.q).1 _
  have p : y.q (Launch.main m) = l :=
    if_pos (e:=x.q (Launch.main m)) (t:=l)
      (show mate (Launch.main m) = Launch.main m from rfl)
  have even : y.q (Launch.main m) % 2 = 0 := by
    rw [p]
    unfold l Launch.start
    omega
  have u : 0 ≤ Launch.gap l r.2 :=
    le_trans zero_le_one (limits d Q α a f (at_peak x)).bound.1
  rw [run_val]
  exact (Activation.run v e k (Launch.before a (Q *ᵥ α)).checked
    (h:=Launch.main m) (by rfl) even u).1

end
end FastLDMI.Audit.Signed
