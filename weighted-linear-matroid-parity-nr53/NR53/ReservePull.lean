import NR53.ReserveDirectory
import NR53.DelayedLines
import NR53.DelayedPull

/-! Activating a dormant part needs one header write. Its name was not shared with any other part. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Reserve
open Finset

section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
open Matrix Skew Skew.Hubs Skew.Hubs.Delayed Classical
variable {U H : Type} [Fintype H] [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {M : Table F H (Fin n)}
  {L : Posted F (Fin n)} {σ : Fin n → ℕ}
  {p : Pane F} {q : Index} {u : Stick F} {z y : Fin n → F} {a b : Fin n}
variable {g₀ g₁ : H} {o : Log F} {d₀ : I → ℝ}
variable {r₀ r₁ : Dir} {x₀ : Data F} {h₀ : Header} {f₀ : ℕ → Prop}

def put (r : Dir) (j : ℕ) (v : Header) : Dir := (r.1,store r.2 j v)
def openAt (x : Data F) (r : Dir) (i t : ℕ) :=
  put r (x.2.1 i) (i,t,decide (i = x.2.1 i))

theorem at_put (t : h₀.2.1 ≠ 0) : atKey (put r₀ j h₀) j = h₀ := by
  simp only [atKey,put,store_same,ite_eq_right t]

theorem at_other (t : i ≠ j) : atKey (put r₀ j h₀) i = atKey r₀ i := by
  simp only [atKey,put,store_other _ _ t]

theorem Tracks.activate (r : Tracks R r₀ M k) (e : InputOK R x₀)
    (w : Delayed.Frame E M L σ) (d : ¬(M (R.ofAxis a)).live)
    (v : First D L σ a t z) :
    Tracks R (openAt x₀ r₀ a.val t) (wake R M a t z) k := by
  have eq : R.leader (wake R M a t z) = R.leader M := funext (w.wake_leader d)
  refine ⟨r.height,by rw [eq];exact r.tree,?_⟩
  intro g
  rw [eq,openAt,e.hub]
  by_cases m : g = R.ofAxis a
  · subst g
    rw [w.alone _ (mt (w.touched _) d),wake_here,addr,at_put (w.pos v.issued).ne']
    refine Prod.ext rfl (Prod.ext rfl ?_)
    simp only [title]
    split
    next e => exact decide_eq_true (congrArg Fin.val e)
    next e => exact decide_eq_false (mt Fin.ext e)
  have h : R.leader M g ≠ R.ofAxis a := by
    intro p
    have q := w.anchor g
    rw [p] at q
    exact m (w.dead d q).symm
  rw [at_other (show addr R (R.leader M g) ≠ (R.hub (R.ofAxis a)).val
    from (addr_inj R).ne h),r.cells,wake_away m]

/-! After a union a single write changes the group header, regardless of how many old parts are represented by its balancing root. -/
def retitle (r : Dir) (links : Union.Links) (j : ℕ) :=
  put (links,r.2) j ((atKey r j).1,(atKey r j).2.1,true)

theorem leader_merge {d : Fin n → Prop} :
    R.leader (Hubs.merge M g₀ d) g₁ =
    if Hubs.hit M d g₁ then R.leader M g₀ else R.leader M g₁ := by
  rw [Compatible.leader_eq,fromCell];split <;> rfl

theorem Tracks.combine {d : Fin n → Prop} {links : Union.Links}
    (r : Tracks R r₀ M k) (b : Delayed.Sheet E M) (t : (M g₀).live)
    (u : Hubs.hit M d g₀)
    (e : Union.Represents (addr R) (R.leader (Hubs.merge M g₀ d)) links) :
    Tracks R (retitle r₀ links (addr R (R.leader M g₀))) (Hubs.merge M g₀ d) k := by
  refine ⟨r.height,e,?_⟩
  intro g
  rw [leader_merge,Hubs.merge,retitle]
  split
  next m =>
    rw [r.cells,at_put (h₀:=((title (M g₀)).1,(title (M g₀)).2.1,true)) (Nat.ne_of_gt t)]
    simp [title]
  next m =>
    have h : R.leader M g ≠ R.leader M g₀ := by
      intro h;apply m;unfold Hubs.hit;rw [b.eq h];exact u
    rw [at_other ((addr_inj R).ne h)]
    exact r.cells _

/-! Pulling back a pin uses a single binary union. The earlier parent keeps its public name even when its root moves. -/
def pullDir (x : Data F) (r : Dir) (k i j : ℕ) :=
  retitle r (Union.merge r.1 k (x.2.1 j) (x.2.1 i)) (keyAt x r k j)

theorem same_name (w : Delayed.Sheet E M) :
    R.leader M g₀ = R.leader M g₁ ↔ (M g₀).pin = (M g₁).pin :=
  ⟨fun h => congrArg Cell.pin (w.eq h),fun h => congrArg R.ofAxis h⟩

theorem pull_name (w : Delayed.Sheet E M) (a b : Fin n) :
    R.leader (pull R M a b) = Union.join (R.leader M) (R.ofAxis b) (R.ofAxis a) := by
  funext g
  rw [pull,leader_merge,Union.join]
  simp only [Hubs.hit,two,label,← same_name w]
  split_ifs <;> grind

theorem Tracks.pull_ok (r : Tracks R r₀ M k) (h : InputOK R x₀)
    (w : Delayed.Sheet E M) (l : (M (R.ofAxis b)).live) (a : Fin n) :
    Tracks R (pullDir x₀ r₀ k a.val b.val) (pull R M a b) k := by
  rw [pullDir,r.name h,h.hub,h.hub]
  apply r.combine (d:=two R M a b) w l (Or.inr rfl : Hubs.hit M (two R M a b) (R.ofAxis b))
  change Union.Represents (addr R) (R.leader (pull R M a b)) _
  rw [pull_name w]
  exact r.tree.merge r.height _ _

end

/-! Opening a part and changing the retained name involve a bounded number of array and index operations. -/
section
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k i j r s t l h : ℕ}
open Front
variable {d : Ids} {f : ℕ → ℕ}
variable {x : I → X} {p₁ : X → Pane F} {q₁ : X → Index} {y₁ : X → Stick F}
  {k₁ i₁ j₁ : X → ℕ} {a₁ : X → Reply}
variable {o₁ : X → Log F} {x₁ : X → Data F} {d₁ : X → Ids}
  {r₁ : X → Dir} {v₁ : X → Union.Links} {w₁ : X → Header}

theorem fixed_clear : Fixed F (fun _ : X => clear) := by
  have a : Fixed F (fun _ : X => fun _ : ℕ => 0) := (Fixed.num 0).empty
  exact (a.pair (a.pair a)).pair
    ((Fixed.num 0).pair ((Fixed.num 0).pair (.bit false))).empty

theorem fixed_atKey (r : Fixed F r₁) (i : Fixed F i₁) :
    Fixed F (fun x => atKey (r₁ x) (i₁ x)) := by
  have b := r.snd.get i
  exact .by_test (b.snd.fst.eq (.num 0)) (i.pair ((Fixed.num 0).pair (.bit false))) b

theorem fixed_put (r : Fixed F r₁) (i : Fixed F i₁) (u : Fixed F w₁) :
    Fixed F (fun x => put (r₁ x) (i₁ x) (w₁ x)) :=
  r.fst.pair (r.snd.put i u)

theorem fixed_retitle (r : Fixed F r₁) (v : Fixed F v₁) (i : Fixed F i₁) :
    Fixed F (fun x => retitle (r₁ x) (v₁ x) (i₁ x)) := by
  have h := fixed_atKey r i
  exact fixed_put (v.pair r.snd) i (h.fst.pair (h.snd.fst.pair (.bit true)))

theorem fixed_openAt (u : Fixed F x₁) (r : Fixed F r₁) (i : Fixed F i₁) (t : Fixed F k₁) :
    Fixed F (fun x => openAt (x₁ x) (r₁ x) (i₁ x) (k₁ x)) :=
  fixed_put r (u.snd.fst.get i) (i.pair (t.pair (i.eq (u.snd.fst.get i))))

end

end NR53.Reserve
