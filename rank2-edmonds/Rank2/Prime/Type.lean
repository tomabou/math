import Rank2.Prime.Weighted

/-! The three defect patterns on a prime graph. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}

open scoped Classical

theorem Standard.gap_diag (hw : Standard W) (i : Fin m) : gap W i i = 0 :=
  sub_eq_zero.mpr (hw.pivot _).symm

theorem Standard.far (hw : Standard W) (hd : gap W i j ≠ 0) : Far W i j :=
  ⟨fun e => hd (e ▸ hw.gap_diag _),by by_contra h; exact hd (hw.nogap h)⟩

theorem Standard.sym (hw : Standard W) (hn : Far W i j) : Far W j i :=
  ⟨hn.1.symm,hw.noEdge hn.2⟩

theorem no_center (hw : Standard W) (hn : Cut.NoCenter W) (i : Fin m) : ∃ j, Far W i j := by
  by_contra! he
  apply hn i
  intro j hj h
  exact he j ⟨Ne.symm hj,hw.noEdge h⟩

theorem positive_iff (hw : Standard W) (i : Fin m) :
    Positive W i ↔ ∃ j, bit W i j ≠ 0 := by
  simp [Positive,hw.defect_eq]

theorem edge_induct {V : Type} {E : V → V → Prop} (hp : Naji.Prime E)
    {u : V → Prop} (h : ∀ i j, E i j → u i → u j) {i : V} (hi : u i)
    (j : V) : u j := by
  by_contra hj
  let s := {x | u x}
  have hcut : Naji.Rectangle E s sᶜ := by
    intro k hk l hl he
    exact (hl (h k l he hk)).elim
  rcases hp.simple s hcut with hs|hs
  · obtain ⟨k,e⟩ := hp.has i
    exact hp.ne e (hs hi (h _ _ e hi))
  · obtain ⟨k,e⟩ := hp.has j
    exact hp.ne e (hs hj (fun he => hj (h _ _ (hp.symm e) he)))

theorem edge_constant {V A : Type} {E : V → V → Prop} (hp : Naji.Prime E)
    {u : V → A} (h : ∀ ⦃i j⦄, E i j → u i = u j) (i j : V) : u i = u j :=
  edge_induct hp (u := fun k => u i = u k) (fun _ _ e eq => eq.trans (h e)) (i := i) rfl j

theorem zmod_cases (e : ZMod 2) : e = 0 ∨ e = 1 := by
  fin_cases e
  · exact .inl rfl
  · exact .inr rfl

theorem zmod_sum (e f : ZMod 2) : e + f = 0 ↔ e = f := by
  rcases zmod_cases e with rfl|rfl <;> rcases zmod_cases f with rfl|rfl <;> decide

structure Switched (W : Cells m K) (u : Fin m → Prop) : Prop where
  separated : ∀ ⦃i j⦄, Edge W i j → (u i ↔ ¬u j)
  on : ∀ ⦃i j⦄, Far W i j → (u i ↔ gap W i j ≠ 0)

theorem Pattern.split (hp : Pattern W) (hh : Naji.Homogeneous) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) : Balanced W ∨ Full W ∨ ∃ u, Switched W u := by
  obtain ⟨u,c,hg',he⟩ := hh hg (hp.naji (fun _ _ e => hg.symm e))
  have hl (i j : Fin m) (hn : Far W i j) : gap W i j = 0 ↔ u i = 0 := by
    rw [←hw.defect_eq,←bit_zero,hg' i j hn.1 (fun e => e hn.2)]
  have hm (i j : Fin m) (e : Edge W i j) : u i + u j + c = 0 :=
    (he i j e).symm.trans (hp.noedge e)
  by_cases hc : c = 0
  · have hu : ∀ i j, u i = u j := by
      apply edge_constant hg
      intro i j e
      exact (zmod_sum ..).mp (by simpa [hc] using hm i j e)
    by_cases hf : ∀ i, u i = 0
    · left
      intro i j
      by_contra h
      exact h ((hl i j (hw.far h)).mpr (hf i))
    · push Not at hf
      obtain ⟨l,hl'⟩ := hf
      exact .inr (.inl (fun i j hn he => hl' ((hu l i).trans ((hl i j hn).mp he))))
  right; right
  refine ⟨fun i => u i ≠ 0,?_,fun i j hn => (not_congr (hl i j hn)).symm⟩
  intro i j e
  have hn : u i ≠ u j := by
    intro h
    have hz := hm i j e
    rw [(zmod_sum ..).mpr h,zero_add] at hz
    exact hc hz
  change (u i ≠ 0) ↔ ¬(u j ≠ 0)
  rcases zmod_cases (u i) with h|h <;> rcases zmod_cases (u j) with h'|h' <;>
    simp [h,h'] at hn ⊢

theorem Switched.half {u : Fin m → Prop} (hs : Switched W u) (hw : Standard W)
    (hn : Cut.NoCenter W) : Half W := by
  have hu (i : Fin m) : Positive W i ↔ u i := by
    constructor
    · rintro ⟨j,hj⟩
      exact (hs.on (hw.far hj)).mpr hj
    · intro h
      obtain ⟨j,hj⟩ := no_center hw hn i
      exact ⟨j,(hs.on hj).mp h⟩
  refine ⟨fun i j he => ?_,fun i _ hf hi => (hs.on hf).mp ((hu i).mp hi)⟩
  rw [hu i,hu j,hs.separated he]

theorem Pattern.kind (hp : Pattern W) (hh : Naji.Homogeneous) (hw : Standard W)
    (hg : Naji.Prime (Edge W)) (hn : Cut.NoCenter W) :
    Balanced W ∨ Full W ∨ Half W := by
  rcases hp.split hh hw hg with e|e|⟨u,hs⟩
  · exact .inl e
  · exact .inr (.inl e)
  · exact .inr (.inr (hs.half hw hn))

theorem Full.lock (hf : Full W) (hw : Standard W) (hi : Far W i j) : Locked W i j :=
  (hw.locked_iff).mpr (.inl (hf hi))

theorem Half.lock (hf : Half W) (hw : Standard W) (hi : Far W i j)
    (hu : Positive W i ∨ Positive W j) : Locked W i j :=
  hw.locked_iff.mpr (hu.imp (hf.on hi) (hf.on (hw.sym hi)))

theorem Silent.straight (h : Silent W (Support.all m)) (hf : Full W) : Straight W := by
  refine ⟨fun _ _ _ hi hj e => h.line_eq rfl rfl rfl hi.2 hj.2 e,?_⟩
  exact fun _ _ _ hi hj e => (h.components rfl rfl rfl (hf.lock h.standard hi) hj.2 e).1

end Rank2.Prime
