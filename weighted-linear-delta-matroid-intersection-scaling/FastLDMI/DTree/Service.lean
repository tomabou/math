import FastLDMI.DTree.Meter

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Tier.Service
open MM Arms.Dag
namespace Root
variable {A : LDMI.Mat (Axes T I) K} {c : Tier.Record I} {U t : Finset T}
    {p : T → ℤ} {w : I → ℤ} {P : Tier.Book (Axes T I) K}
    {u₀ : Store (Axes T I) K} {Y : Bin (Axes T I) K} {M : Polar.Change (Axes T I) K}
    {k m : ℕ} {σ : Axes T I ≃ Fin m} {J : Stream.Jobs (Axes T I) K k}
    {policy : Policy} {z : Route.Locus policy J}

variable {x : Ends T} {X : Traverse.State (Axes T I) K}
    {q : Processor K} {d N : ℕ} {R : ℝ} {exec : Inquiry (Axes T I) K}
    {φ : Axes T I → ℕ} {u : Registry (name u₀.m)}

/-! # A certified picker for the physical scaling service

Compared with the usual service contract the stronger postcondition
retains evidence of a nonempty response at every newly opened branch
used by the returned support.
-/

def Proves (pick : Picker T I K) (a₀ : Axis T) (b₀ : Axis I) (r : Axis (Axes T I))
    (policy : Policy) (price : Tariff) :=
  ∀ {A c U p w P u₀ M Y a b x j l d want}
    (s : Seat A c U p w P (Store.toBed u₀) M) (_ : Cache P Y All u₀ M)
    (_ : Flux.Known c Y) (_ : want = true → Success s)
    (_ : Stream.Output r policy u₀ Y a b x j l d)
    (z : Route.Locus policy j.events) (_ : z.stage 0 = x)
    (_ : z.contact = Route.roots (z.stage 0)) (_ : z.stage j.tape.length = beginFrom u₀ Y),
    let h := pick a₀ b₀ r want U ⟨c,Y,u₀⟩ x j
    Selects want U Y u₀ z j.axis h.val.1 h.val.2 ∧
    Informs z j.axis j.tape.length (Sectional.pull j.axis h.val.2) ∧
      h.time ≤ price h.val.2.card (a-l) (b-d)

theorem Proves.solves {pick : Picker T I K} {a₀ : Axis T} {b₀ : Axis I}
    {r : Axis (Axes T I)} {price : Tariff} (h : Proves pick a₀ b₀ r policy price) :
    Solves pick a₀ b₀ r policy price := by
  intro A c U p w P u₀ M Y a b x j l d want s u v w y z x₀ c₀ t₀
  obtain ⟨q,_,p⟩ := h s u v w y z x₀ c₀ t₀
  exact ⟨q,p⟩

variable [DecidableEq K]

def pick (T I : Type) [DecidableEq T] [DecidableEq I] [Fintype I] [Fintype T]
    (q : Processor K) : Picker T I K :=
  fun a _ r want U f X j => do
    let A ← Route.load r X
    Pulse.invoke (project q a r want U f.tree X j A)

theorem pick_ok (eng : Engine K q N d R) (a₀ : Axis T) (b₀ : Axis I) (r : Axis (Axes T I))
    (n : r.len ≤ N) (policy : Policy) :
    Proves (pick T I q) a₀ b₀ r policy (tariff R d r.len) := by
  intro A c U p w P u₀ M Y a b x j l g want s _ _ ok u z x₀ c₀ t₀
  subst x
  obtain ⟨⟨v,f⟩,t⟩ := project_ok eng a₀ r n s ok j u z c₀ t₀
  simp only [pick,Pulse.bind_val,Pulse.bind_time,Pulse.invoke_val,Pulse.invoke_time,
    Route.load_val,← c₀]
  exact ⟨v,f,by have h := Route.load_time r (z.stage 0); omega⟩

theorem sparse_picker {g₀ : MM.Kernels} {ε S T' C D : ℝ} (real : MM.Realizes g₀ ε S T' C D)
    (sc : Online.Scale C D ε (6*(N+1)) d R)
    (a₀ : Axis T) (b₀ : Axis I) (r : Axis (Axes T I)) (n : r.len ≤ N) (policy : Policy) :
    Proves (pick T I (sparse K g₀)) a₀ b₀ r policy (tariff R d r.len) :=
  pick_ok (sparse_ok real sc) a₀ b₀ r n policy

end Root

end
end FastLDMI.DTree
