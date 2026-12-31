import Rank2.Internal.CriteriaAccept

/-! Finding an exterior induced path without computing the modular
decomposition. The anchor has a singleton maximal clan. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Star

variable {m : ℕ} {K : Type} [Field K] {W : Cells m K} {A : Mid m K}
    {V : Set (Fin m)} {v i j p q k x y z a b : Fin m} {u : Bool}

structure Anchor (W : Cells m K) (V : Set (Fin m)) (v : Fin m) : Prop
    extends BothColors W V where
  root : v ∈ V
  single : ∀ x ∈ V, x ≠ v → ¬Kin W V v x

def side (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) :=
  {i | i ∈ V ∧ Color W u v i}

def Fork (W : Cells m K) (V : Set (Fin m)) (v : Fin m) (u : Bool) (i j t : Fin m) :=
  i ∈ side W V v u ∧ j ∈ side W V v u ∧ t ∈ side W V v (!u) ∧
  (if u then ¬Color W true i j else Color W true i j) ∧
  Color W true t i ∧ ¬Color W true t j

def Plain (W : Cells m K) (V : Set (Fin m)) (v : Fin m) :=
  ∀ u i j t, ¬Fork W V v u i j t

structure Four (W : Cells m K) (V : Set (Fin m)) (i j p q : Fin m) : Prop where
  one : i ∈ V
  two : j ∈ V
  three : p ∈ V
  four : q ∈ V
  path : Path4 W i j p q
  red : ¬Kin W V i j
  blue : ¬Kin W V i q

namespace Anchor

theorem far (h : Anchor W V v) (hi : i ∈ side W V v u) : ¬Kin W V v i :=
  h.single i hi.1 (hi.2.ne (h.scalar _ h.root)).symm

theorem other (h : Anchor W V v) (hi : i ∈ V) (hn : i ≠ v) (hh : i ∉ side W V v u) :
    i ∈ side W V v (!u) :=
  ⟨hi,h.cross h.root hi (h.single _ hi hn) (fun hc => hh ⟨hi,hc⟩)⟩

theorem disjoint (h : Anchor W V v) (hi : i ∈ side W V v u)
    (hj : j ∈ side W V v (!u)) : ¬Kin W V i j := by
  intro he
  have hx := (he.other h.toBothColors h.root (fun e => h.far hi e.symm) hi.2.rev).rev
  exact hx.excludes (h.proper _ h.root _ hj.1) hj.2

theorem nonempty (h : Anchor W V v) (u : Bool) : (side W V v u).Nonempty := by
  obtain ⟨i,hi,_,hh⟩ := h.beyond h.root u; exact ⟨i,hi,hh⟩

theorem path_blue (h : Anchor W V v) (hi : i ∈ side W V v true)
    (hj : j ∈ side W V v false) (hn : ¬Color W true i j) : Color W false i j :=
  h.cross hi.1 hj.1 (h.disjoint hi hj) hn

theorem apart (h : Anchor W V v) (hi : i ∈ side W V v u)
    (hx : x ∈ side W V v (!u)) (ha : Color W true x i)
    (hb : ¬Color W true x j) : ¬Kin W V i j :=
  fun he => hb (((he.red hx.1 (h.disjoint hi hx)).mp ha.rev).rev)

theorem fork_high (h : Anchor W V v) (hf : Fork W V v true i j x) :
    Four W V j v i x := by
  obtain ⟨hi,hj,hx,ha,hb,hc⟩ := hf
  have hn := h.apart hi hx hb hc
  have hd := h.path_blue hj hx (fun hg => hc hg.rev)
  have hg : Color W false i j := h.cross hi.1 hj.1 hn (u := true) ha
  exact ⟨hj.1,h.root,hi.1,hx.1,⟨hj.2.rev,hi.2.rev,hb.rev,hg.rev,hd,hx.2⟩,
    fun he => h.far hj he.symm,h.disjoint hj hx⟩

theorem fork_low (h : Anchor W V v) (hf : Fork W V v false i j x) :
    Four W V v x i j := by
  obtain ⟨hi,hj,hx,ha,hb,hc⟩ := hf
  exact ⟨h.root,hx.1,hi.1,hj.1,⟨hx.2,hb.rev,ha,hi.2,hj.2,h.path_blue hx hj hc⟩,
    h.far hx,h.far hj⟩

end Anchor
end Rank2.Internal.Star
