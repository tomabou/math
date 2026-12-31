import Rank2.Forest.ExposureNetwork

/-! Growth on a fixed neighborhood. An obstruction to extension
would either expose unequal neighborhoods of a fork or separate
the interaction graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose
open Internal Internal.Cut Pencil Transfer Internal.Bridge
open scoped Classical Matrix

variable {m : ℕ} {K L : Type} [Field K] [Field L]
    {i j k l x r y u v t : Fin m} {W : Cells m K} {s : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}


open Rank2.Prime (Edge H P Q R gap Standard Locked angle sigma first third Silent clean)

variable {X Y T V : Set (Fin m)}


def Tied (W : Cells m K) :=
  ∀ ⦃x u r t⦄, Fork W x u r → Edge W x t → Edge W u t

def Forks (W : Cells m K) (r x u : Fin m) := Fork W x u r

structure Fan (W : Cells m K) (r : Fin m) (X : Set (Fin m)) : Prop where
  adjacent : ∀ x ∈ X, Edge W x r
  spread : Star.Spread (Forks W r) X
  closed : ∀ ⦃x u⦄, x ∈ X → Fork W x u r → u ∈ X

theorem fan (he : Edge W x r) :
    Fan W r (Star.group (Forks W r) Set.univ x) := by
  have hs := Star.group_stable (Forks W r) Set.univ x
  refine ⟨?_,spread_group (fun _ _ _ _ e => Fork.swap e) (Set.mem_univ x),
    fun _ _ hi h => hs _ hi _ trivial h⟩
  exact fun _ hi => hi.2 {j | Edge W j r} (Set.subset_univ _) he
    (fun _ _ _ _ e => Fork.right e)

namespace Fan
variable (h : Fan W r X)
include h

theorem same (ht : Tied W) (hx : x ∈ X) (hu : u ∈ X) (he : Edge W x t) :
    Edge W u t := by
  have eq := h.spread {i | i ∈ X ∧ Edge W i t} (fun _ h => h.1) ⟨x,hx,he⟩
    (fun _ hi _ hj e => ⟨hj,ht e hi.2⟩)
  exact (show u ∈ {i | i ∈ X ∧ Edge W i t} by rwa [eq]).2

theorem break_at (hg : Good W) (hx : x ∈ X) (hu : u ∈ X) (hn : ¬FitsCells W x r u t) :
    ∃ v ∈ X, ∃ i ∈ X, Fork W v i r ∧ ¬FitsCells W v r i t := by
  by_contra! ho
  let T := {j | j ∈ X ∧ FitsCells W x r j t}
  have eh : T = X := h.spread _ (fun _ hi => hi.1)
    ⟨x,hx,hg.row_self (h.adjacent _ hx) _⟩ (fun p hp q hq e =>
      ⟨hq,hg.propagate (h.adjacent _ hp.1) (ho p hp.1 q hq e) hp.2⟩)
  exact hn (show u ∈ T by rwa [eh]).2

theorem extend (hg : Good W) (ht : Tied W) (hc : Star.Spread (Edge W) Set.univ)
    (ha : Grow W) (hx : x ∈ X) (hu : u ∈ X) (hf : Fork W x u r) (ho : t ∉ X) :
    FitsCells W x r u t := by
  by_contra hn
  let T := {j | j ∉ X ∧ ¬FitsCells W x r u j}
  have hr : T ≠ Set.univ := fun e =>
    (show r ∈ T by rw [e]; trivial).2 (hg.col_self hf.left u)
  obtain ⟨j,hj,l,hl,he⟩ := hc.edge (Set.subset_univ T) ⟨t,ho,hn⟩ hr
  have hjx : ¬Edge W x j := fun e => hj.2 (hg.fits hf e (ht hf e))
  have hju : ¬Edge W u j := fun e => hjx (ht hf.swap e)
  have ho' : l ∉ X := fun h' => hjx (h.same ht h' hx (hg.reverse he))
  have hh : FitsCells W x r u l := by
    by_contra hh
    exact hl.2 ⟨ho',hh⟩
  exact hj.1 ((ha hf hj.2 hh he hjx hju).elim (h.closed hx) (h.closed hu))

end Fan
end Rank2.Expose

