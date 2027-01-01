import FastLDMI.Dell.Collect

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Dell
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {o' : Event V K} {ζ : Option (Event V K)}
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


open Orchard
variable {w : Work V K} {seed : Store V K} {p₁ p₂ : Pulse (Family V K)}

variable [DecidableEq K]


theorem gather_ok (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L)
    (a : On P univ L A) :
    Collection v M R β P Q D x L (sons univ x.m) (A,A)
      (gather v (work kern v M R P Q D x) x A) (130*(v.len+1)) := by
  have l := Small.Code.uniq v (sons univ x.m)
  have d := Small.Code.toFin v (sons univ x.m)
  have z := all_ok b g (X₀:=(A,A)) a l (le_of_eq d)
  rw [d] at z
  have e : (gather v (work kern v M R P Q D x) x A).val =
      (Orchard.scan v (work kern v M R P Q D x) univ x (A,A)
        (Small.Code.listing v (sons univ x.m))).val := by
    simp only [gather,bind_val,allRoots_val,Pulse.fst,Pulse.snd,Pulse.join,ref_val,
      Small.Code.listing]
  refine ⟨z.row.replace (m:=100*(v.len+1)) e ?_ (by omega),?_⟩
  · have := allRoots_le v x.m
    have := collect_le v (sons univ x.m)
    simp only [gather,bind_time,bind_val,allRoots_val,Pulse.fst,Pulse.snd,Pulse.join,ref_val,
      ref_time,Small.Code.listing]
    omega
  rw [e];exact z.one

theorem univAll : inside (univ : Finset V) = All := by
  ext i
  exact iff_of_true (mem_univ i) trivial

theorem fullSpan : Span (inside (univ : Finset V)) id := by
  rw [univAll]
  exact Span.all V

theorem all_on (a : On P univ L A) : A = Table.inBasis L (-P.mat) := by
  simpa only [submatrix_id_id] using a (fullSpan (V:=V))

theorem all_expand (x : Store V K) : expand univ x = x := by
  unfold expand
  have e : pad univ x.m = x.m := by funext i;simp [pad]
  have f : Isle.cut univ x.B = x.B := by ext;simp [Isle.cut]
  rw [e,f,show (fun i => if i ∈ (univ : Finset V) then x.nodes i else .point) = x.nodes from
    by funext i; simp]


end
end FastLDMI.Dell
