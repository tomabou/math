import FastLDMI.Orchard.Append

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Orchard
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
variable {v : Axis V}  {Z : Matrix V W K} {ρ : List (Event V K)}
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

variable {Z₂ Y₃ Z₃ : V → Matrix V V K} {F₁ : V → Store V K}


open Harbor
variable {p : ℕ} {is : List V} {u₁ u₂ : ℕ}


variable {kern : MM.Kernels} {z₀ : Answer V K} {d₀ : ℕ}



open Glen
variable {root : V} {tail : List (Event V K)} {top₀ : Event V K} {a₀ : Option V}

variable {a₁ a₂ : ℤ}

open Amber
variable {level rate : ℕ}

variable {w : Work V K}

variable {p₁ p₂ : Pulse (Family V K)}


def start (v : Axis V) (x : Store V K) (X : Ink V K) := do
  let F ← tab v (fun _ => ref x)
  Pulse.join F X

def scan (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (X : Ink V K) :
    List V → Pulse (Family V K)
  | [] => Pulse.inspect ([] : List V) (fun _ => start v x X) (fun _ _ => start v x X)
  | i::is => Pulse.inspect (i::is) (fun _ => start v x X)
      (fun j _ => append v w C x j (scan v w C x X is))

theorem scan_ok (s : Contract v M R level rate P Q D w) (b : is.Nodup)
    (a : Ready M R level P Q D C x B is.toFinset n X₀) :
    Row v M R level rate P Q D C x B is.toFinset n X₀ (scan v w C x X₀ is)
      (20*(v.len+1)) := by
  induction is with
  | nil =>
    rw [List.toFinset_nil]
    refine ⟨⟨_,_,_,Harbor.Group.empty M D P Q C x B (fun _ => x),Sent.refl ..⟩,?_⟩
    have := tab_le v (p:=fun _ => ref x) (n:=1) (fun _ => le_rfl)
    simp only [scan,inspect,start,bind_time,Pulse.join,budget,sum_empty,mul_zero,add_zero]
    omega
  | cons i is ih =>
    obtain ⟨g,b⟩ := List.nodup_cons.mp b
    rw [List.toFinset_cons] at a ⊢
    refine (ih b (a.mono (subset_insert ..))).push s a (by simpa) rfl ?_
    change 4 + (append v w C x i (scan v w C x X₀ is)).time ≤
      (append v w C x i (scan v w C x X₀ is)).time + 4
    omega

def list (v : Axis V) (w : Work V K) (C : Finset V) (x : Store V K) (X : Ink V K)
    (G : Finset V) := do
  let l ← collect v G
  scan v w C x X l

theorem list_ok (s : Contract v M R level rate P Q D w)
    (a : Ready M R level P Q D C x B G n X₀) :
    Row v M R level rate P Q D C x B G n X₀ (list v w C x X₀ G) (60*(v.len+1)) := by
  have d := Small.Code.uniq v G
  have t := Small.Code.toFin v G
  have r := scan_ok s d (t.symm ▸ a : Ready M R level P Q D C x B
    (Small.Code.listing v G).toFinset n X₀)
  rw [t] at r
  refine r.replace (m:=3+v.len*27+1) ?_ ?_ (by omega)
  · rfl
  rw [list,bind_time,Small.Code.listing]
  have := collect_le v G
  omega


end
end FastLDMI.Orchard
