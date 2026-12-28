import GMP.Vault.Pair

/-! # Converting two lookups to an answer in the lower family -/

namespace GMP.Vault

open GMP.Cost GMP.Panels GMP.Queries GMP.Reduction.ArrayCode
open GMP.Near.Fixed GMP.Structures
open GMP.Tour.History (Data)
open GMP.Panels.Thick (Today Four Query)
open GMP.Panels.Dispatch (Request Keys)

variable {E Y W X Z A : Type} {n m k i j t b d c : ℕ}
  {G : Instance (Fin n) (Fin m)} {x : X} {z : Z}
  {unit : Thick.Device W Data}


open Ranks.Port (result)
open GMP.Console (sheet)
open Tracks (Badge)

variable {S : Type} {F : Thick.Device W Data} {fee : ℕ → ℕ} {u : State F}
  {book : Bundle F} {front : Static W} {a : S} {l r : Query}

def view (u : State F) : Static W := (u.1.1,u.2)

variable {g : Static W × X → Header S} {f : S × Four × Four → Z}
    (request : Formula Bit g) (out : Formula Bit f)

def run (F : Thick.Device W Data) {g : Static W × X → Header S} {f : S × Four × Four → Z}
    (request : Formula Bit g) (out : Formula Bit f) (z : State F × X) : Run (State F × Z) :=
  Cost.bind (request.run (view z.1,z.2)) fun a =>
  Cost.bind (frame (both F) (view z.1,z.1.1.2,a)) fun b =>
  Cost.bind (out.run b.2.2) fun w =>
    ret (((b.1.1,b.2.1),b.1.2),w)

theorem run_checked (total : Thick.Total F fee) :
    Checked Bit (run F request out) := by
  unfold run view
  certify_cost [request.check,both_checked (S := S) total,out.check]

def value (F : Thick.Device W Data) (book : Bundle F) (f : S × Four × Four → Z)
    (v : Header S) :=
  f (v.2.1,answer F book v.1 v.2.2.1,answer F book v.1 v.2.2.2)

attribute [local irreducible] both

theorem ran (cost : ∀ v, (request.run v).2 ≤ b) (endCost : ∀ v, (out.run v).2 ≤ d)
    (ok : Priced u.1.2 (g (view u,x)).1 c) :
    result (run F request out (u,x)) u (value F u.1.2 f (g (view u,x))) (b+(2*c+28)+d+3) := by
  let v := g (view u,x)
  have a := both_spec ok v.2.1 v.2.2.1 v.2.2.2
  have eq : (both F (u.1.2,g (view u,x))).1 =
      (u.1.2,v.2.1,answer F u.1.2 v.1 v.2.2.1,answer F u.1.2 v.1 v.2.2.2) := a.1
  have pay : (both F (u.1.2,g (view u,x))).2 ≤ 2*c+28 := a.2
  have start := cost (view u,x)
  have stop := endCost (v.2.1,answer F u.1.2 v.1 v.2.2.1,answer F u.1.2 v.1 v.2.2.2)
  simp only [result,run,Cost.bind,frame,request.value,eq,out.value,ret]
  exact ⟨rfl,by omega⟩
end GMP.Vault
