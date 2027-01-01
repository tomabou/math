import FastLDMI.Arms.TJ.Loom.Place

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Loom

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j a : V}
    {k n q c u : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}

variable {W : Site V K} {Q R : List (Site V K)} {z y : ℕ}
    {b : ℕ} {G : TF.Book V K b} {price : V → ℤ} {o : Extended.Reply V K}
    {U U' U'' : List (TF.Entry V K)} {e e' : TF.Entry V K}
    {P L M : List (Band (Fin n) V K)} {X Y : Band (Fin n) V K}
    {v : Fin n → V → K} {tgt : Fin n → Finset V} {l : ℕ}
    {C : Board (Fin n) K} {J : List (Label (Fin n) K)} {T : List (Fin n × Fin n)}
open Shield

variable {N N' : List (Block V K)} {Z : Block V K}

/-- Used solely to transfer facts about the storage layout and the
retrieval stacks. Evaluation is proved on the genuine array of circuits. -/
inductive Same : List (TF.Entry V K) → List (TF.Entry V K) → Prop
  | nil : Same [] []
  | cons {p n E H fetch U U'} :
      (∀ r, (E r : Measured (List K)).time = (H r : Measured (List K)).time) →
      (∀ r, (E r).result.length = (H r).result.length) →
      Same U U' →
      Same (⟨p,⟨n,E,fetch⟩⟩::U) (⟨p,⟨n,H,fetch⟩⟩::U')

theorem Links.reference (z : Links h B s D m c v tgt l N P) :
    ∃ U, Pack h B c v tgt l U P ∧ Same (flat N) U := by
  induction z with
  | nil => exact ⟨_,.nil,.nil⟩
  | @cons l N P X o b G pos p y a _ ih =>
    obtain ⟨U,g,t⟩ := ih
    let ref : TF.Engine V K := ⟨o.api.width,fun r =>
      ⟨List.ofFn (fun i => r ⬝ᵥ G.arm i),(o.api.eval r).time⟩,o.api.fetch⟩
    have q : Good ref G c :=
      ⟨p.good.size,fun _ => rfl,p.good.time,p.good.exists_fetch,p.good.fetch_spec⟩
    refine ⟨_,.cons p.rule q y a g,?_⟩
    change Same (⟨o.pivot,⟨o.api.width,o.api.eval,o.api.fetch⟩⟩::flat N) _
    rw [p.pivot]
    exact .cons (fun _ => rfl) (fun r => by simp [ref,p.good.run]) t

namespace Same

theorem symm (z : Same U U') : Same U' U := by
  induction z with
  | nil => exact .nil
  | cons v w _ ih => exact .cons (fun i => (v i).symm) (fun i => (w i).symm) ih

theorem width_eq (z : Same U U') : width U = width U' := by
  induction z with
  | nil => rfl
  | cons _ _ _ ih => simp only [width,ih]

theorem slot_eq (z : Same U U') (i : ℕ) (p : V) (l : ℕ) :
    slot p i l U = slot p i l U' := by
  induction z generalizing l with
  | nil => rfl
  | cons _ _ _ ih => simp only [slot,ih]

theorem load_eq (z : Same U U') (r : V → K) :
    (load r U).time = (load r U').time ∧
      (load r U).result.length = (load r U').result.length := by
  induction z with
  | nil => exact ⟨rfl,rfl⟩
  | cons b v _ ih =>
    simp only [load,b,v,List.length_append,List.length_cons,List.length_reverse,emitCost_eq,ih,true_and]

theorem fill_eq (z : Same U U') (r : V → K) :
    (fill n U r).time = (fill n U' r).time := by
  simp only [fill,emitCost_eq,(z.load_eq r).1,(z.load_eq r).2]

end Same

end Loom

end
end FastLDMI.Arms.TJ
