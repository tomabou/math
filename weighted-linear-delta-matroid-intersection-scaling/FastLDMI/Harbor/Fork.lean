import FastLDMI.Harbor.Sent

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Harbor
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


open Atlas
variable {X₀ X₁ X₂ X₃ : Ink V K} {H : Matrix V V K} {I : Finset V}
    {x₁ x₂ x₃ : Store V K}

variable {H₁ H₂ H₃ : Matrix V V K} {p₀ : V} {r : List (Event V K)} 
open Brook


theorem legal (w : Branch P (inside C) h q L l f b B) :
    Shear.Legal C (stamp C h l f b) :=
  ⟨Subset.rfl,w.center,(if_pos (show h ∈ C from w.center)).trans w.ready.1,
    fun i t => by_contra fun a => t (if_neg a)⟩

theorem descend (w : Branch P (inside C) h q L l f b B) :
    Rotates C L B (Veil.act (stamp C h l f b)) := by
  refine ⟨stays_act (legal w),?_⟩
  intro U _ _ e s
  obtain ⟨i,d⟩ := s.fill _ w.center
  rw [bridge,w.map s i d,Matrix.mul_assoc,mul_nonsing_inv _ (w.low.unit s),Matrix.mul_one]
  ext j k
  simp only [Veil.act,stamp,submatrix_apply,Polar.fan,Matrix.updateRow_apply,
    Function.comp_apply,← d,s.inj.eq_iff,if_pos (show e k ∈ C from s.mem k),Matrix.one_apply]

def index (v : Axis V) (o : Event V K) := probe v o.scope o.hub

def load (v : Axis V) (o : Event V K) (X : Ink V K) : Ink V K :=
  let A := move (Veil.act o) X
  (A.1,A.2.updateRow (index v o) o.row)

theorem load_sent (v : Axis V) (o : Event V K) (t : o.hub ∈ o.scope) (X : Ink V K) :
    Sent v o.scope.card (Veil.act o) X (load v o X) := by
  refine ⟨rfl,?_⟩
  intro i b
  have h : i ≠ index v o := by
    intro g
    rw [g] at b
    have d : place v (index v o) + 1 = o.scope.card := place_probe v ⟨_,t⟩ _
    omega
  exact updateRow_ne h .. 

theorem On.down (a : On P C L X₀.1) (d : Surface P (inside C) x.toBed L)
    (w : Branch P (inside C) h q L l f b B) :
    On P C B (load v (stamp C h l f b) X₀).1 :=
  a.change d (descend w) rfl


end
end FastLDMI.Harbor
