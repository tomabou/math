import Rank2.Internal.Mask

/-! Scan external vertices until the first failed probe. The returned
mask contains the failure and the untested vertices. The cost is
charged to the number of successful probes plus one, and to one
linear scan through the masks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut

abbrev Reply (m : ℕ) := Both Flag (Both (AddrV m) (Mask m))

variable {m w h : ℕ} {K : Type} [Field K] [DecidableEq K] {g : Gauge K}
    {D : Wire} {x : D K} {X Y : Set (Fin m)} {o u v : Fin m} {b : Bool}
    {T : Fin m → Prop}

structure ReplyOK (T : Fin m → Prop) (X Y : Set (Fin m)) (b : Bool) (u : Fin m) : Prop where
  sub : Y ⊆ X
  verified : ∀ v ∈ X, v ∉ Y → T v
  result : (b = true → u ∈ Y ∧ ¬T u) ∧ (b = false → Y = ∅)

theorem ReplyOK.add (h : ReplyOK T (X \ {v}) Y b u) (ht : T v) :
    ReplyOK T X Y b u := by
  refine ⟨h.sub.trans Set.sdiff_subset,?_,h.result⟩
  intro z hz hy
  by_cases he : z = v
  · exact he.symm ▸ ht
  exact h.verified _ ⟨hz,he⟩ hy

def challenge (o : Fin m) (r : Fin m → Code D Flag) :
    List (Fin m) → Code (Both D (Mask m)) (Reply m)
  | [] => .pair (.flag false) (.pair (.addr o) .snd)
  | i::l =>
    let next := challenge o r l
    .cond (.atIdx .snd i)
      (.cond (.seq .fst (r i))
        (.seq (.pair .fst (.write .snd (.addr i) (.flag false))) next)
        (.pair (.flag true) (.pair (.addr i) .snd))) next

theorem drop_card (hv : v ∈ X) : (X \ {v}).ncard + 1 = X.ncard := by
  rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr hv),Set.ncard_singleton]
  have := (Set.ncard_pos ..).mpr (show X.Nonempty from ⟨v,hv⟩)
  omega

theorem challenge_ok {r : Fin m → Code D Flag} (o : Fin m) (hx : Low g h D x)
    (hr : ∀ i, Tests g (r i) x (T i) w h) (l : List (Fin m))
    (hl : ∀ i ∈ X, i ∈ l) :
    ∃ Y b u W, ReplyOK T X Y b u ∧
      Cost g (challenge o r l) (x,included X) (b,u,included Y) W h ∧
      W+Y.ncard*w ≤ 2+l.length*7+(X.ncard+1)*w := by
  induction l generalizing X with
  | nil =>
    have he : X = ∅ := Set.eq_empty_of_forall_notMem (fun i hi => by simpa using hl i hi)
    subst X
    have hm := Cost.snd (A := D) (B := Mask m) x (low_mask g ∅)
    have hf := Cost.flag g (A := Both D (Mask m)) (x,included ∅) false
    have ha := Cost.addr g (A := Both D (Mask m)) (x,included ∅) o
    rw [challenge]
    exact ⟨∅,false,o,2,⟨Set.Subset.rfl,fun _ hv => False.elim hv,by simp⟩,
      (hf.pair (ha.pair hm)).weaken le_rfl (Nat.zero_le _),by simp⟩
  | cons i l ih =>
    have hm := Cost.snd (A := D) (B := Mask m) x (low_mask g X)
    have hd := Cost.fst (B := D) (D := Mask m) hx (included X)
    have ht := at_mask hm i
    rw [challenge,List.length_cons,Nat.succ_mul]
    by_cases hi : i ∈ X
    · obtain ⟨a,ha,he⟩ := hr i
      have hp := Tests.make (hd.seq ha) he
      by_cases hu : T i
      · have hs : ∀ j ∈ X \ {i}, j ∈ l := fun j hj =>
          (List.mem_cons.mp (hl _ hj.1)).resolve_left hj.2
        obtain ⟨Y,b,u,W,hy,hc,hw⟩ := ih hs
        have hf := Cost.flag g (A := Both D (Mask m)) (x,included X) false
        have hv := hm.write hf i
        rw [erase_mask] at hv
        refine ⟨Y,b,u,w+7+W,hy.add hu,?_,?_⟩
        · exact (ht.pos hi (hp.pos hu ((hd.pair hv).seq hc))).weaken (by omega) (by omega)
        · rw [drop_card hi] at hw
          rw [Nat.succ_mul]
          omega
      · have hf := Cost.flag g (A := Both D (Mask m)) (x,included X) true
        have ha := Cost.addr g (A := Both D (Mask m)) (x,included X) i
        refine ⟨X,true,i,w+6,⟨Set.Subset.rfl,fun _ h h' => False.elim (h' h),by simp [hi,hu]⟩,
          ?_,?_⟩
        · exact (ht.pos hi (hp.neg hu (hf.pair (ha.pair hm)))).weaken (by omega) (by omega)
        · rw [Nat.succ_mul]; omega
    · have hs : ∀ j ∈ X, j ∈ l := fun j hj =>
        (List.mem_cons.mp (hl j hj)).resolve_left (fun e => hi (e ▸ hj))
      obtain ⟨Y,b,u,W,hy,hc,hw⟩ := ih hs
      refine ⟨Y,b,u,2+(1+W),hy,?_,by omega⟩
      exact (ht.neg hi hc).weaken le_rfl (by omega)

end Rank2.Internal.Cut

