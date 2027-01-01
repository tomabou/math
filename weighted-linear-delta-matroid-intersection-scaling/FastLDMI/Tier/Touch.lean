import FastLDMI.Tier.Fill
import FastLDMI.Maintain.Lengthen

/-!
# Extending and shortening a root without exposing a held subtree
-/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Tier
open Polar Bundle Arbor Motion
noncomputable section

variable {V U K : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype U] [DecidableEq U]
  {P : Book V K} {Y : Bin V K} {C D : V → Prop} {h i j : V}
  {M A N : Polar.Change V K} {e : U → V} {k : U} {q : V → ℤ}
  {x y : Store V K} {u θ : ℤ} {d : Decision V K} {f : V → K}

namespace Move
variable (z : Move P Y x M d u θ)
include z

theorem lengthen (p : d.mode h = .full) (w : d.group h = h)
    (m : x.m h = h) (eq : (fun i => x.m i = h) = Group d h) (n : ¬Many x d h) :
    Front P Y (Group d h) h (d.next x.m x.q u) (stageMap x d M)
      (longer d.row u (revise P.mate x d) h (x.nodes h)) (θ-u) := by
  have a := z.seed p w
  have v : Retag (Group d h) h d.row (stageMap x d M) M := z.updated p w n
  have shift := z.shift_full p w
  have ready : ∀ i, Group d h i → d.row i ≠ 0 → x.q h ≤ x.q i :=
    fun i y n => (a.level i y n).le
  have old := z.node m
  rw [eq] at old
  obtain ⟨st,guard⟩ := old
  have coord (L : Matrix V V K) : Retouch (Group d h) h d.row (d.forward * L) L :=
    z.consistent.retouch a.normalized _
  cases e : x.nodes h with
  | point =>
    rw [e] at st
    cases st with
    | point t b =>
      exact ⟨.point (t.retag v b.member (coord _)) (Retouch.point (coord _) b a.normalized),trivial⟩
  | pair R J =>
    rw [e] at st
    cases st with
    | pair t b =>
      refine ⟨.pair (t.retag v b.hub (coord _))
        (b.retouch t.alt (coord _) a.normalized shift ?_),trivial⟩
      intro i j g k
      have s : x.m i = h := by change (fun r => x.m r = h) i; rw [eq]; exact g
      rw [Retouch.pair (coord _) b a.normalized g k,revise,of_apply,s,e]
      by_cases r : i = h
      · subst i; simp [Book.plain]
      simp [r,Ne.symm r]
  | fork l f y b =>
    rw [e] at st guard
    refine ⟨?_,guard.lift (by have := z.time.positive; omega) _⟩
    cases st with
    | fork r kids => exact .fork (r.retouch v a.normalized ready shift
        (add_pos r.positive z.time.positive)) kids
    | held r kids => exact .held (r.retouch v a.normalized ready shift
        (add_pos r.positive z.time.positive)) kids

theorem shorten (m : x.m h = h) (p : d.mode h = .pin) :
    Tip P Y (fun i => x.m i = h) h (d.next x.m x.q u) (stageMap x d M)
      (θ-u) (shorter u (x.nodes h)) := by
  let C := fun i => x.m i = h
  have a : Agrees C (d.next x.m x.q u) (d.next x.m x.q u) M (stageMap x d M) :=
    ⟨fun _ _ => rfl,(z.passive m (by rw [p]; decide)).2⟩
  obtain ⟨st,guard⟩ := z.node m
  have t := z.shift_pin p
  cases e : x.nodes h with
  | point =>
    rw [e] at st
    cases st with
    | point y b => exact .closed ⟨(Stored.point y b).congr rfl a,trivial⟩
  | pair R J =>
    rw [e] at st
    cases st with
    | pair y b =>
      have v := b.retouch y.alt Retouch.refl (by simp) t b.read
      exact .closed ⟨(Stored.pair y v).congr rfl a,trivial⟩
  | fork l f w b =>
    rw [e] at st guard
    have y := z.time.length h l f w b (by rw [m,e]) p
    cases st with
    | @fork _ _ _ _ _ _ _ _ _ N _ r kids =>
      rcases y.eq_or_lt with rfl|g
      · rw [shorter,add_neg_cancel]
        have s (i : V) (v : C i) : d.next x.m x.q u i = w.q i := by
          rw [t _ v,r.prices _ v]; split <;> omega
        have ca : Cache P Y C ⟨w,b⟩ N := ⟨r.low,kids⟩
        refine Tip.expired ca (guard.below (ca.separated r.split)) r.ready.1
          (fun i v n => ?_) s ?_
        · rw [s _ m,s _ v]; exact r.ready.2 _ v n
        intro U _ _ e v k a₀
        rw [block_eq v a.2]; exact r.map v _ a₀
      exact .closed ⟨(Stored.fork (r.length t (by omega)) kids).congr rfl a,
        guard.lift (by omega) _⟩
    | held r kids =>
      have g := guard.pinned r.owner
      exact .closed ⟨(Stored.held (r.length t (by have := z.step; omega)) kids).congr rfl a,
        guard.lift (by omega) _⟩

end Move

end
end FastLDMI.Tier
