import Rank2.Internal.AuditRoads
import Rank2.Forest.ExposureOpening

/-! Comparisons whose input is a full previously read transcript.
The existence of a graph certificate is used exclusively to prove the
precondition of a concrete sweep. The graph carried to the next stage
comes from the parent array returned by that sweep. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit.Play
open Internal Internal.Cut Expose.Play Expose.Device Rank2.Forest
open Rank2.Prime (Edge)
open Internal.Bridge (frames)
open scoped Classical

variable {m d n b i : ℕ} {X Y : Set (Fin m)}
  {x y u v r t : Fin m} {G : Roads m} {f : Gear d m (frames m)} {P : Claim m}

def relation (a : PairAt m → Bool) : Grow.Relation m := fun i j => a (i,j) = true

theorem snapshot (o : Fin m) {a : PairAt m → Bool}
    (hk : ∀ R : Roads m, Recorded R o → game f R 0 b (start m)) :
    Expose.Device.Solves f 0 (m*m*unitFee (frames m) + bill f 0 b)
      (signed (initialRequest m) Finset.univ readEdge a) := by
  let E := relation a
  refine Dispatch.before o (s := Dispatch.sweep _ o E Set.univ {o})
    (S := Grow.Forest E {o} Set.univ) ?_ ?_
  · intro K _ _ g x M he
    obtain ⟨R,hR⟩ := snapshot_road o he.1 he.2
    have hr : Reaches Set.univ {o} E := by
      intro T ht hu hn
      obtain ⟨i,hi,j,hj,h⟩ := R.linked.edge ht ⟨o,hu rfl⟩ hn
      exact ⟨i,hi,j,hj,hR _ h⟩
    exact Dispatch.sweep_ok g x o hr (Set.subset_univ _)
  intro p h
  apply Expose.Device.Solves.infer (hk h.span (record h))
  intro K _ M he
  have e : Opening M := he.1
  have hs : ∀ i ∈ Set.univ, ∀ j ∈ Set.univ, E i j → E j i := by
    intro i _ j _ h
    exact (he.2 (j,i) (Finset.mem_univ _)).mpr ((system e.local_ e.active).symm
      ((he.2 (i,j) (Finset.mem_univ _)).mp h))
  exact useRoad (G := h.span) (v := a) (fun ⟨_,_⟩ ht => h.edge hs ht) he

theorem network (x r y : Fin m)
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → Edge W x r ∧ x ≠ y ∧ y ≠ r)
    (hk : ∀ N : Net x r y, Directed N → game f G i b (add P (openNet N))) :
    game f G i (m*m+(m*m+(m*m+b))) P := by
  have h := rules f G
  apply h.all
  have eq : Fintype.card (PairAt m) = m*m := by simp [PairAt]
  conv => arg 4; lhs; rw [←eq]
  apply h.inspect (arcList x r)
  intro a
  let E := relation a
  refine Dispatch.pay x (s := Dispatch.sweep _ x E {r}ᶜ {x,y})
    (S := Grow.Forest E {x,y} {r}ᶜ) ?_ ?_
  · intro K _ _ g w W hw
    obtain ⟨hx,hxy,hy⟩ := he hw.1.1
    obtain ⟨N,hn⟩ := Net.exist hw.1.2 hx hxy hy hw.2
    have hr : Reaches {r}ᶜ {x,y} E := N.linked.mono (fun _ _ h => hn _ h)
    have hx' : x ≠ r := by
      rintro rfl
      exact hx (hw.1.2.1.diag _)
    exact Dispatch.sweep_ok g w x hr (Set.insert_subset hx' (Set.singleton_subset_iff.mpr hy))
  intro p hp
  refine h.infer ?_ (hk hp.net ⟨p,rfl⟩)
  exact fun e => ⟨e.1.1,fun {u t} ht => (e.2 (u,t)).mp (hp.arrow ht).2.2⟩

def pick (D : Wire) (a : PairAt m → Bool) : Select D (PairAt m) :=
  Flow.choose (fun z => .flag (a z)) Finset.univ.toList

theorem measured (o : Fin m) (a : PairAt m → Bool)
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W → ∃ z, a z = true)
    (hk : ∀ z, a z = true → game f G i b P) : game f G i (m*m+b) P := by
  refine Dispatch.pay o (s := pick _ a) (S := fun z => a z = true) ?_ hk
  intro K _ _ g w W hw
  obtain ⟨z,hz⟩ := he hw
  have hp := Selects.pick (l := Finset.univ.toList) (a := w)
    (q := fun z => .flag (a z)) (w := 1) (h := 0) (g := g) (fun z => a z = true)
    (fun z _ => by simpa using (Cost.flag g (A := Desk d m (frames m)) w (a z)).run)
    ⟨z,by simp,hz⟩
  refine (hp.change (Q := fun z => a z = true) fun _ e => e.2).weaken ?_ le_rfl
  simp only [Finset.length_toList,Finset.card_univ,PairAt,Fintype.card_prod,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (by unfold Dispatch.rate; omega)

def equalMasks (D : Wire) (X Y : Set (Fin m)) : Select D Bool :=
  Flow.branch (Frag.every (fun i : Fin m => .flag (decide (i ∈ X ↔ i ∈ Y))))
    (.label true) (.label false)

theorem compare (o : Fin m) (X Y : Set (Fin m))
    (hy : X = Y → game f G i b P) (hn : X ≠ Y → game f G i b P) :
    game f G i (m+b) P := by
  refine Dispatch.pay o (s := equalMasks _ X Y) (S := fun a => a = true ↔ X = Y) ?_ ?_
  · intro K _ _ g w W _
    have ht := Tests.every (T := fun i => i ∈ X ↔ i ∈ Y)
      (fun i => Tests.make (Cost.flag g (A := Desk d m (frames m)) w (decide (i ∈ X ↔ i ∈ Y)))
        decide_eq_true_iff)
    have ht' := ht.iff Set.ext_iff.symm
    refine (Selects.cond (v := 0) (b := 0) (f := .label true) (r := .label false)
      (P := fun a => a = true ↔ X = Y) (ht'.flag _ decide_eq_true_iff).run
      (fun e => Selects.label (by simp [e])) (fun e => Selects.label (by simp [e]))).weaken ?_ le_rfl
    rw [Fintype.card_fin]
    have : 0 < m := Nat.zero_lt_of_lt o.isLt
    unfold Dispatch.rate
    nlinarith
  intro a ha
  cases a
  · exact hn (fun e => Bool.false_ne_true (ha.mpr e))
  exact hy (ha.mp rfl)

end Rank2.Audit.Play
