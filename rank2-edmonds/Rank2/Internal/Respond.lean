import Rank2.Internal.Bank

/-! Turn an initial rejection into a concrete obstruction at some
regular point. A bad pair is already such an obstruction. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star.Board
open Pencil Transfer Surface BoolMM
open Bridge (Twin Side)

variable {m d w h b j L : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {A C : Mid m K} {z : Fin d → K} {c : Fin m → K}
    {k : Fin m} {s : Names m} {u : Bool}
    {E : Kit d m L} {F : Fee} {hL : 0 < L}

def urgent (d m : ℕ) : Code (Decided d m) (Signal m) :=
  let S : Code (Decided d m) (Plan.Sites m) := .seq (.seq .snd .snd) .snd
  .pair (origin m) (Panel.record (S.atIdx 0) (S.atIdx 1) (S.atIdx 0) (S.atIdx 1))

def develop (E : Kit d m L) (hL : 0 < L) (o : Fin m) : Code (Decided d m) (Signal m) :=
  .seq (begin d m L) (grow E.rebuild E.avoid hL (close L o E.library) (2*m) le_rfl)

def respond (E : Kit d m L) (hL : 0 < L) (o : Fin m) : Code (Decided d m) (Signal m) :=
  .cond (.seq (.seq .snd .snd) .fst) (develop E hL o) (urgent d m)

def developW (m L : ℕ) (F : Fee) :=
  beginW m L + (growW m L F.avoid F.thin (2*m) + closeW m L F.bool)

def developH (m L b : ℕ) (F : Fee) :=
  max (max b (Panel.peak b))
    (max (growH m L b (F.height b) F.N F.T F.P)
      (closeH m L b (F.height b) F.B))

def respondW (m L : ℕ) (F : Fee) := 1+(m*3+72+developW m L F)
def respondH (m L b : ℕ) (F : Fee) := max 2 (developH m L b F)

namespace Fit
variable (hc : Fit g b z k c A C) (he : E.Valid F) (hL : 0 < L) (o : Fin m)
include hc he

theorem urgent_ok (hh : Panel.Bad (face A k) (leaves k) (s 0) (s 1)) :
    Yields g (urgent d m) (body z k c A C,true,false,s) (Alarm A C c k) (m*3+72) 2 := by
  have ha := (Peek.snd (A := Body d m) (B := Panel.Receipt m)
    g (body z k c A C) (true,false,s)).right.right.cost (h := 0) (fun _ => trivial)
  have h₀ := (ha.get 0).weaken (W := 16) (by decide) le_rfl
  have h₁ := (ha.get 1).weaken (W := 16) (by decide) le_rfl
  have hr := Panel.record_ok h₀ h₁ h₀ h₁
  refine ⟨_,(origin_ok (D := Decided d m) g (body z k c A C,true,false,s) m).pair hr,0,0,
    ?_,resolves_zero C,?_⟩
  · change Resolves A (scales (amp 0 c)) 0
    rw [amp_zero]; exact resolves_zero A
  · rw [advance_zero,advance_zero]
    exact hh.broken (hc.rich he).many (fun _ hi => hc.center.live hi)

theorem develop_ok (hd : Draft (face A k) (leaves k) s) :
    Yields g (develop E hL o) (body z k c A C,true,true,s) (Alarm A C c k)
      (developW m L F) (developH m L b F) := by
  obtain ⟨T,ht,hv,hy⟩ := hc.begin_ok hd L
  subst s
  have hg := start_good (hc.limits he) hc.alphabet hc.center hd hv L
  have hq := grow_ok (hc.rich he).many he.avoid he.thin he.rows he.cols hL
    (close_ok (g := g) (b := b) (h := 2*b+3) (j := F.height b) (z := z) (k := k) (c := c)
      (W := face A k) (T := T) (A := A) (C := C) L o (hc.rich he) he.bool) (2*m) le_rfl
  rw [empty] at hq
  exact Yields.seq hy (hq _ ⟨_,_,_,_,hg,
    fun i _ => ⟨Book.blank_empty _ _,Book.blank_empty _ _⟩,rfl⟩)

theorem respond_ok (hv : Panel.Verdict A k (face A k) (true,u,s)) :
    Yields g (respond E hL o) (body z k c A C,true,u,s) (Alarm A C c k)
      (respondW m L F) (respondH m L b F) := by
  have ht := (Peek.snd (A := Body d m) (B := Panel.Receipt m)
    g (body z k c A C) (true,u,s)).right.left.cost (h := 0) trivial
  cases u
  · obtain ⟨x,hx,hh⟩ := hc.urgent_ok he hv
    exact ⟨_,(ht.cond (p := develop E hL o) (q := urgent d m) hx).weaken
      (by unfold respondW; omega) (by unfold respondH; omega),hh⟩
  · obtain ⟨x,hx,hh⟩ := hc.develop_ok he hL o hv
    exact ⟨_,(ht.cond (p := develop E hL o) (q := urgent d m) hx).weaken
      (by unfold respondW; omega) (by unfold respondH; omega),hh⟩

end Fit
end Rank2.Internal.Star.Board
