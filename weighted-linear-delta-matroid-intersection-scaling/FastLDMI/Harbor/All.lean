import FastLDMI.Harbor.Group

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} 
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable  {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}

open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}
variable {S : V → Answer V K} {Y₂ : V → Matrix V V K} {F : V → Store V K}


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V}  
open Brook

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


namespace Group
variable (r : Group M D P Q C x L (sons C x.m) F H Y₂ Z₂)
    (o : Forest P (inside C) x L) (g : Raise P Q (inside C))
include r

theorem all_kept : Stays C H := Atlas.widen r.confined zone_sub

theorem shifts (j : V) (a : j ∈ sons C x.m) :
    stable M (part C x.m j) (Balance.old x j) (F j) := (r.fixed j a).shift

include o in
theorem agrees (s : Span (inside C) e) :
    H.submatrix e e = (rotate x.m (answers F Z₂)).submatrix e e := by
  ext i j
  have d := source o.toSurface (s.mem j)
  rw [submatrix_apply,r.columns _ (s.mem j) d]
  change _ = if x.m (e i) = x.m (e j) then Z₂ (x.m (e i)) (e i) (e j) else 0
  split
  · rw [show x.m (e i) = x.m (e j) by assumption]
  rename_i u
  by_contra k
  exact u (mem_part.mp (((r.fixed _ d).localMap.1 k).mpr (mem_part.mpr ⟨s.mem j,rfl⟩))).2

include o g

theorem children :
    Children (Fintype.card V+1) P Q C x L (answers F Z₂) Y₂ :=
  ⟨o,g,fun i d => (r.fixed i d).solved⟩

theorem turn : Rotates C L (blockMap x.m Y₂) H :=
  ⟨r.all_kept,fun s => (r.agrees o s).trans ((r.children o g).bridge_eq s)⟩

theorem table (p : On P C L X₀.1) (q : Sent v n H X₀ X₁) :
    On Q C (blockMap x.m Y₂) X₁.1 := by
  rw [q.table];exact p.change o.toSurface (r.turn o g) g.mat

theorem solved : ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
    Repaired e (inside C) P Q x (joined C x (answers F Z₂)) L (blockMap x.m Y₂) := by
  intro U _ _ e t
  have w := r.children o g
  exact ⟨o,w.forest,w.price t⟩

end Group


end
end FastLDMI.Harbor
