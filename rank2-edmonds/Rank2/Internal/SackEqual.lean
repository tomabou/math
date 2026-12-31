import Rank2.Internal.SackSlope

/-! The two types of prime tables obey the same squared product law on
edges and on directed nonedges carrying a defect. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack
open Rank2.Prime (Edge H gap clean Silent Standard Half Full Positive Far)
open Pulse (Rigid Includes)
open Bag (Live Graph Side Cluster Rep Partition induce tie heads)
open Set
variable {m n r : ℕ} {K I : Type} [Field K]
    {W Z : Cells m K} {Y : I → Cells m K} {σ : Fin n → Fin m}
    {i j k l a b c d x y u v : Fin m}

def Shares (W : Cells m K) (i j k a b : Fin m) :=
  H W i j ^ 2 * gap W k b ^ 2 = H W k j ^ 2 * gap W i a ^ 2

def MatchSq (W : Cells m K) (i j k l a b c d : Fin m) :=
  H W i j ^ 2 * gap W k c ^ 2 * gap W l d ^ 2 =
    H W k l ^ 2 * gap W i a ^ 2 * gap W j b ^ 2

structure Equal (W : Cells m K) (Y : I → Cells m K) : Prop where
  share : ∀ i j k a b, (∀ s, Shares (Y s) i j k a b) → Shares W i j k a b
  pair : ∀ i j k l a b c d,
    (∀ s, MatchSq (Y s) i j k l a b c d) → MatchSq W i j k l a b c d
  minor : ∀ i j k l, (∀ s, H (Y s) i j * H (Y s) k l = H (Y s) i l * H (Y s) k j) →
    H W i j * H W k l = H W i l * H W k j

theorem Equal.view' (q : Equal W Y) (σ : Fin n → Fin m) :
    Equal (view W σ) (fun s => view (Y s) σ) :=
  ⟨fun _ _ _ _ _ h => q.share _ _ _ _ _ h,fun _ _ _ _ _ _ _ _ h => q.pair _ _ _ _ _ _ _ _ h,
    fun _ _ _ _ h => q.minor _ _ _ _ h⟩

theorem Equal.split {f : Fin m → Fin m} (q : Equal W Y) (h : ∀ s, Radial (Y s) f) :
    Radial W f :=
  fun _ _ _ _ e u v => q.minor _ _ _ _ (fun s => h s e u v)

structure Scale (W : Cells m K) (u : Fin m → K) (c : K) : Prop where
  low : ∀ ⦃i j⦄, gap W i j ≠ 0 → gap W i j ^ 2 = u i
  edge : ∀ ⦃i j⦄, Edge W i j → H W i j ^ 2 = u i * u j * c

theorem weights (h : Rigid W) : ∃ u c, Scale W u c := by
  rcases h.kind with hf|hs
  · obtain ⟨u,c,r⟩ := Rank2.Prime.squared Naji.homogeneous h.prime h.standard hf
      h.silent.lines h.silent.angles
    exact ⟨u,c,fun _ _ e => r.gapSq (h.standard.far e),r.edgeSq⟩
  obtain ⟨r,hr⟩ := hs.factor_exists h.prime h.silent
  refine ⟨fun i => r i^2,1,fun i j e => hr.off (h.standard.far e) ⟨j,e⟩,?_⟩
  intro i j e
  rw [hr.on e,mul_pow,mul_one]

theorem shared (h : Rigid W) (e : Edge W i j) (f : Edge W k j)
    (ha : gap W i a ≠ 0) (hb : gap W k b ≠ 0) : Shares W i j k a b := by
  obtain ⟨u,c,r⟩ := weights h
  rw [Shares,r.edge e,r.edge f,r.low ha,r.low hb]
  ring

theorem compare (h : Rigid W) (e : Edge W i j) (f : Edge W k l)
    (ha : gap W i a ≠ 0) (hb : gap W j b ≠ 0) (hc : gap W k c ≠ 0) (hd : gap W l d ≠ 0) :
    MatchSq W i j k l a b c d := by
  obtain ⟨u,t,r⟩ := weights h
  rw [MatchSq,r.edge e,r.edge f,r.low ha,r.low hb,r.low hc,r.low hd]
  ring

theorem Shares.support (h : Shares W i j k a b) :
    Edge W i j ∧ gap W k b ≠ 0 ↔ Edge W k j ∧ gap W i a ≠ 0 := by
  unfold Shares at h
  have he := not_congr (congrArg (· = 0) h).to_iff
  simpa only [Edge,←ne_eq,mul_ne_zero_iff,pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0)] using he

theorem MatchSq.support (h : MatchSq W i j k l a b c d)
    (hk : Edge W k l) (hc : gap W k c ≠ 0) (hd : gap W l d ≠ 0) :
    Edge W i j ↔ gap W i a ≠ 0 ∧ gap W j b ≠ 0 := by
  unfold MatchSq at h
  have he := not_congr (congrArg (· = 0) h).to_iff
  have ht : H W k l ≠ 0 := hk
  simp only [←ne_eq,mul_ne_zero_iff,pow_ne_zero_iff (by decide : (2:ℕ) ≠ 0)] at he
  exact (show _ ↔ _ from ⟨fun e => ⟨(he.mp ⟨⟨e,hc⟩,hd⟩).1.2,(he.mp ⟨⟨e,hc⟩,hd⟩).2⟩,
    fun e => (he.mpr ⟨⟨ht,e.1⟩,e.2⟩).1.1⟩)

end Rank2.Internal.Sack
