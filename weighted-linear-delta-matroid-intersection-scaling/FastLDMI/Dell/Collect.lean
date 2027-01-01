import FastLDMI.Dell.Group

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


set_option maxHeartbeats 48000 in
theorem all_ok (b : Glen.Plan kern K v M β R) (g : Whole M R P Q D x L)
    (a : On P univ L X₀.1) (l : is.Nodup) (a₀ : is.toFinset ⊆ sons univ x.m) :
    Collection v M R β P Q D x L is.toFinset X₀
      (Orchard.scan v (work kern v M R P Q D x) univ x X₀ is) (20*(v.len+1)) := by
  induction is with
  | nil =>
    rw [List.toFinset_nil]
    refine ⟨⟨⟨_,_,_,Harbor.Group.empty M D P Q univ x L (fun _ => x),Sent.refl ..⟩,?_⟩,
      fun _ t => (notMem_empty _ t).elim⟩
    have := tab_le v (p:=fun _ => ref x) (n:=1) (fun _ => le_rfl)
    simp only [scan,inspect,Orchard.start,bind_time,Pulse.join,budget,sum_empty,mul_zero,add_zero]
    omega
  | cons i is ih =>
    obtain ⟨h,l⟩ := List.nodup_cons.mp l
    rw [List.toFinset_cons] at a₀ ⊢
    obtain ⟨e,t⟩ := insert_subset_iff.mp a₀
    refine push b g a (ih l t) e (by simpa) ?_ ?_
    · rfl
    let p := Orchard.scan v (work kern v M R P Q D x) univ x X₀ is
    let g := Orchard.append v (work kern v M R P Q D x) univ x i p
    exact (add_comm 4 g.time).le

def allRoots (v : Axis V) (m : V → V) := do
  let C ← mask v (fun _ => ref true)
  let G ← Small.Code.roots v C m
  Pulse.join C G

theorem allRoots_val (v : Axis V) (m : V → V) :
    (allRoots v m).val = (univ,sons univ m) := by
  have t : (mask v (fun _ => ref true)).val = univ := by ext; simp [mask_val,Axis.mem_bits]
  simp only [allRoots,bind_val,t,Small.Code.roots_val,Pulse.join]

theorem allRoots_le (v : Axis V) (m : V → V) :
    (allRoots v m).time ≤ 50*(v.len+1) := by
  have := mask_le v (p:=fun _ => ref true) (n:=1) (fun _ => le_rfl)
  have := Small.Code.roots_le v (mask v fun _ => ref true).val m
  simp only [allRoots,bind_time,Pulse.join]
  omega

def gather (v : Axis V) (w : Work V K) (x : Store V K) (A : Matrix V V K) := do
  let X ← Pulse.join A A
  let m ← ref x.m
  let z ← allRoots v m
  let C ← Pulse.fst z
  let G ← Pulse.snd z
  let l ← collect v G
  Orchard.scan v w C x X l


end
end FastLDMI.Dell
