import FastLDMI.Audit.Signed.Launch

/-!
# Identification of the arguments passed to the motion engine

Expose each bind on the same launch instruction, keeping the recursive
motion engine opaque throughout this proof.
-/
open LDMI Matrix Finset
namespace FastLDMI.Audit.Signed
open Polar Bundle Arbor Global TS2 TS2.Recursive
open Pulse (bind_val ref_val)
noncomputable section

variable {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {x : Store (Space m) K} {b : ℤ} {L : Matrix (Space m) (Space m) K}
    {S : Chart (Nodes m) (Fin m) K}

private theorem pull {A B : Type} {p : Pulse A} {q : A → Pulse B} {z : B} {a : A}
    (u : p.val = a) (h : (q a).val = z) : (p >>= q).val = z := by
  rw [bind_val,u,h]

private theorem retain {A B : Type} {p : Pulse A} {q : A → Pulse B} {z : B}
    (h : (q p.val).val = z) : (p >>= q).val = z := h

theorem run_val (d : Axis (Space m)) (β : MM.Bank) (x : Store (Space m) K)
    (Q : PairTable m K) (α : Labels m → K) :
    let r := (Current.spool d Q α x).val
    let l := Launch.start x.q
    (TS2.Launch.run d β x Q α).val =
      (Activation.moving d β mate (Launch.main m) (Launch.gap l r.2)
        (Launch.fresh x l r.1)).val := by
  unfold TS2.Launch.run Launch.on
  apply retain
  apply pull (Tier.Install.partners_val d)
  apply retain
  apply retain
  apply retain
  apply retain
  apply pull (Current.score_val d x.q)
  apply retain
  apply retain
  apply retain
  apply retain
  apply pull (Launch.write_val d x _ _)
  rfl

end
end FastLDMI.Audit.Signed
