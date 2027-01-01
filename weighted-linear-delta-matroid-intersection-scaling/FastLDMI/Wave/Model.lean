import FastLDMI.Wave.Joined

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Wave
open Arms Dag TJ TJ.Cull
noncomputable section

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {ρ η τ : I → K} {i j k p : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {o : Order I} {n : ℕ}

variable {b : Bool} {x : Column I K} {c : K}


def cells (A : Finset I) (s : State I) := live A s.left s.rep

structure Valid (C : Board I K) (A : Finset I) (k : I) (s : State I) : Prop where
  zero : On C A k 0 s.left s.rep
  free : s.free ⊆ cells A s

def Fits (A : Finset I) (s : State I) (ρ : I → K) :=
  ∀ i ∈ cells A s, i ∉ s.free → ρ i = 0

def Printed (C : Board I K) (A : Finset I) (k : I) (s : State I) (ρ : I → K) :=
  On C A k ρ s.left s.rep ∧ Fits A s ρ

structure Turn (C : Board I K) (A : Finset I) (p k : I) (s : State I)
    (x : Column I K) (b y : Bool) (J : Finset I) (ψ : I → I) (P : Script I K)
    (v : Reply I K) : Prop where
  dock : Dock C A p k
  start : Valid C A k s
  new : New A k x b
  probe : Probe (symbols (put C k x)) (step k A b) (insert k s.left) (plug k s.rep) p k J ψ P
  cull : Cull.Result (step k A b) (insert k s.left) (plug k s.rep) J ψ
    (step k s.free y) (P.deck [] (p,k)) v

def result (k : I) (J : Finset I) (ψ : I → I) (v : Reply I K) : State I :=
  ⟨J.erase k,ψ,v.free⟩

variable {s : State I} {y : Bool} {v : Reply I K}

theorem Valid.gap (h : Valid C A k s) : k ∉ cells A s :=
  fun m => h.zero.absent (live_sub h.zero.paint.sub m)

theorem Valid.hidden (h : Valid C A k s) : k ∉ s.free :=
  fun m => h.gap (h.free m)

theorem Valid.first (d : Dock C A p k) (u : U ⊆ univ.erase k) :
    Valid C A k ⟨univ.erase k,id,U⟩ := by
  refine ⟨start d rfl,?_⟩
  intro i m
  by_cases e : i ∈ A
  · exact mem_union_left _ (mem_roots.mpr ⟨e,rfl⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨u m,e⟩)

theorem Valid.root (h : Valid C A k s) (m : i ∈ A) : s.rep i ∈ cells A s :=
  mem_union_left _ (h.zero.paint.fixed _ m)

theorem Valid.atZero (h : Valid C A k s) : Printed C A k s (0 : I → K) :=
  ⟨h.zero,fun _ _ _ => rfl⟩

theorem next_zero : next k (0 : I → K) 0 = 0 := by ext i;by_cases d : i = k <;> simp [next,d]


end
end FastLDMI.Wave
