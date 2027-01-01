import FastLDMI.Brook.Level
import FastLDMI.Atlas.Main

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Balance
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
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

open Meter
variable {p₀ : V} {w₀ : Answer V K} {X : V → Twig V K} {Y₃ : V → Matrix V V K}


theorem old_piece (C : Finset V) (x : Store V K) (h : V) :
    Keep (part C x.m h) C (Small.tree h x.q (x.nodes h)) x := by
  intro i g
  have a := (mem_part.mp g).2
  refine ⟨a.symm,rfl,rfl,?_⟩
  change part _ (fun _ => h) h = _
  rw [a]
  ext j
  simp

theorem piece_label (w : Children n P Q C x L S Y₂)
    (g : i ∈ C) : (Small.start C x S).m i = unionM x.m S i := if_pos g

theorem new_piece (w : Children n P Q C x L S Y₂) (h : V) :
    Keep (part C x.m h) C (S h).out (Small.start C x S) := by
  intro i g
  obtain ⟨p,e⟩ := mem_part.mp g
  subst h
  refine ⟨(piece_label w p).symm,rfl,?_,?_⟩
  · change _ = if unionM x.m S i ∈ C then
      (S (x.m (unionM x.m S i))).out.nodes (unionM x.m S i) else Twig.point
    rw [if_pos (w.domain p),w.returns p];rfl
  rw [piece_label w p]
  ext j
  by_cases k : j ∈ C
  · rw [mem_part,mem_part (m:=(Small.start C x S).m),piece_label w k]
    exact (congrFun (w.region_eq p) j).symm.to_iff
  simp [k]

theorem equal_at (k : Keep J C x y) (g : i ∈ J) (d : j ∈ J) :
    joint x i j = joint y i j := by
  obtain ⟨p,_,b,_⟩ := k i g
  rw [joint,joint,b,p,(k j d).1]

theorem outside (k : Keep J C x y) (g : i ∈ J) (d : j ∈ C) (n : j ∉ J) :
    joint y i j = 0 := by
  apply if_neg
  intro p
  have e : j ∈ part C y.m (y.m i) := mem_part.mpr ⟨d,p.symm⟩
  rw [← (k i g).2.2.2] at e
  exact n (smaller _ _ _ e)

theorem same (k : Keep J C x y) (s : J ⊆ C) (g : i ∈ J) (M R : ℕ) :
    above M J x i = above M C y i ∧
    tall R J (top M J x) i = tall R C (top M C y) i ∧
    volume J (top M J x) i = volume C (top M C y) i :=
  same_scope s g (fun _ => equal_at k g) (fun _ => outside k g)


end
end FastLDMI.Balance
