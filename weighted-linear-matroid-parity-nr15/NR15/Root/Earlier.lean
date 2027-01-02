import NR15.Root.StampLoss

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}


variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

namespace Sheet
variable {x y z x₀ x₁ x₂ : Sheet F}

variable {D : Finset ℕ}

variable {J : Net.Plan} {η : ℕ → Finset I}

variable {v₀ : ℕ → I → F} {g₀ : I → F}

variable {a₀ b₀ : ℕ} {θ : ℕ → F}

def Earlier (X : Finset ℕ) (x : Sheet F) (i j n : ℕ) :=
  Below X x.cols x.link (max (x.link i) (x.link j)) (min (x.link i) (x.link j)) n

structure Quiet (x : Sheet F) (i j n : ℕ) (θ : ℕ → F) : Prop where
  dedicated : ∀ k ∈ x.live, θ k = 0
  leaders : ∀ k ∈ x.lead, k < n → θ k = 0
  left : θ (x.link i) = 0
  right : θ (x.link j) = 0

theorem Quiet.swap (p : Quiet x i j n θ) : Quiet x j i n θ :=
  ⟨p.dedicated,p.leaders,p.right,p.left⟩

def Muted (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  ∀ n, Earlier X x i j n → ∀ θ : ℕ → F, Quiet x i j n θ → Listens x y θ → Stops θ L

def Shield (X : Finset ℕ) (x : Sheet F) (i j : ℕ) (y : Sheet F) (L : Log F) :=
  Erases x i j y L ∧ Muted X x i j y L

theorem Earlier.swap (u : Earlier X x i j n) : Earlier X x j i n := by
  unfold Earlier at *
  rwa [max_comm,min_comm]

theorem Earlier.of_lt (u : x.link j < x.link i) :
    Earlier X x i j n ↔ Below X x.cols x.link (x.link i) (x.link j) n := by
  rw [Earlier,max_eq_left u.le,min_eq_right u.le]

theorem Earlier.both (t : Below X x.cols x.link (x.link i) (x.link j) n)
    (q : Below X x.cols x.link (x.link j) (x.link i) n) :
    Earlier X x i j n := by
  unfold Earlier
  rcases le_total (x.link i) (x.link j) with u|u
  · rwa [max_eq_right u,min_eq_left u]
  rwa [max_eq_left u,min_eq_right u]

variable (h₀ : Appeal X x i j P Q)
include h₀

variable (s : Loud X x.cols (lo x j) (residue X x i j r) k x.live Z L)
include s

theorem Appeal.loan_early :
    Earlier X (x.loan i j k r Z) k x.free k := by
  obtain ⟨_,_,n,p⟩ := h₀.loan_start s
  have t : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  rw [Earlier,t,max_eq_right (show (x.loan i j k r Z).link k ≤ x.free from n.le),
    min_eq_left (show (x.loan i j k r Z).link k ≤ x.free from n.le)]
  exact p

theorem Appeal.loan_loss (p : Erases (x.loan i j k r Z) k x.free y M) :
    y.lead ⊆ x.lead := by
  have t : (x.loan i j k r Z).link x.free = x.free := h₀.good.1.untouched _ h₀.good.1.new
  obtain ⟨_,_,u,_⟩ := h₀.loan_start s
  obtain ⟨_,_,_,_,b⟩ := s.log
  have l : (x.loan i j k r Z).lead = insert x.free x.lead :=
    (h₀.good.shrink b.sub).1.draft_lead .. 
  unfold Erases at p
  rwa [t,max_eq_right (show (x.loan i j k r Z).link k ≤ x.free from u.le),
    l,erase_insert h₀.good.unused] at p

theorem Appeal.loan_route (u : Listens x (x.loan i j k r Z) θ) :
    θ x.free = θ (x.link i) - r * θ (x.link j) := by
  have d := u _ (mem_insert_self ..) h₀.good.1.new
  simpa [loan,draft,shrink,tag,route] using d

theorem Appeal.loan_quiet (u : Listens x (x.loan i j k r Z) θ)
    (t : Quiet x i j n θ) (q : k < n) :
    Quiet (x.loan i j k r Z) k x.free k θ := by
  have f : θ x.free = 0 := by rw [h₀.loan_route s u,t.left,t.right,mul_zero,sub_zero]
  have e := h₀.good.1.untouched _ h₀.good.1.new
  obtain ⟨_,_,_,_,w⟩ := s.log
  have l : (x.loan i j k r Z).lead = insert x.free x.lead :=
    (h₀.good.shrink w.sub).1.draft_lead ..
  refine ⟨fun _ m => t.dedicated _ (w.sub m),?_,
    t.leaders _ (h₀.good.2.self_mem (h₀.good.1.via (h₀.touch s))) ((h₀.good.all _).trans_lt q),?_⟩
  · intro i m b
    rw [l] at m
    rcases mem_insert.mp m with rfl|v
    · exact f
    exact t.leaders _ v (b.trans q)
  change θ (x.link x.free) = 0
  rwa [e]

end Sheet
end Symbol
end NR15.Root.Flag
