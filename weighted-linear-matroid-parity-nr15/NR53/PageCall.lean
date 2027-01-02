import NR53.PageSaved

/-! Access to a node at its stored address, including the uniform dual change on all nonpivot axes. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
open scoped Classical
variable {Z : Region} {d : H → Option Z.H}
variable [Fintype U] {G : R.Resolution} {k : H} {Q : H → Tagged F (Fin n) (Fin p)} 
  {A : Form F (Fin n → F)} {z : Fin n → F} {c e : ℤ}
variable [DecidableEq F] {B : Recovery.Book F} {W : Set ℕ} {s : ℕ} {ρ : Fin n → ℤ}

set_option maxHeartbeats 450000 in
theorem Layer.basic (h : Layer G k pin π σ Q Z d key C g w)
    (lim : p ≤ Z.N) (data : B s = storeSeed (seed n key pin.val C g w l))
    (fresh : s ∉ W) (next : Saved G k π σ Q Z d l B W)
    (add : ∃ t, ∀ i : Fin n, G.together k (R.ofAxis i) → i ≠ pin → ρ i = π i + t) :
    Book.available (mount G k pin z A Q) pin {i | G.together k (R.ofAxis i)} ρ σ
      (true,s,0) (some Z) Z.m B (insert s W) := by
  intro B' eq v c e q
  let a : Argument F := (((Z.m,p),(true,s,0),B'),v)
  have y : route a = a := route_basic rfl
  obtain ⟨u,r⟩ := query_of_add q add
  have page_eq : page (route a) = storeSeed (seed n key pin.val C g w l) := by
    rw [y]
    exact (eq (Set.mem_insert s W)).symm.trans data
  have prev : Set.EqOn B (arrive a).1.2.2 W := by
    rw [arrive,y]
    exact (eq.mono (Set.subset_insert _ _)).trans (before_load (a:=a) fresh)
  have query : Query π σ pin {i | G.together k (R.ofAxis i)} u e (atN n (route a).2) :=
    by rw [y];exact r
  have ans := h.serve (z:=z) (A:=A) page_eq rfl lim rfl rfl query (next.requests prev)
  rw [y] at ans
  exact ans

end NR53.Packing
