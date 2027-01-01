import FastLDMI.Tier.WeakPrice.Start

/-! # The two consuming tests belong to one label -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.WeakPrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}


theorem group_cut (v : Place x g) : Merges x.m g := by
  intro i j e
  rw [← v.root i,e,v.root]

theorem project (v : Cache P Y All x L) (a : Closed x.m c)
    (b : Split c c x.B)
    (h : Admits P (slide x.B * L) t J) :
    Shows (slide (Sectional.keep c x.B) * part (lift c) L * graph (within c (J ∆ t)) 0) ∅ := by
  have s := (sheet_group v).split a
  have u := ((chart_partition ((split_slide b).mul s)).mp h.2).1
  rwa [part_mul (split_slide b) s,part_slide b,within_empty] at u

theorem even_before (r : Alt X) (u : Iso L)
    (d : Shows (slide X * L * graph J 0) ∅) : Polar.Even (L * graph J 0) := by
  have t := (slide_count r).toIso.mul u
  have e := d.even (t.map (coord_plane _)) (by simp)
  have b := (slide_count r).inv.even (t.map (coord_plane _)) e
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,nonsing_inv_mul _ (slide_count r).unit,Matrix.one_mul] at b
  exact b

theorem same_label (v : Cache P Y All x L) (u : Place x g)
    (k : PairAt P.mate i j) (d : Admits P (slide x.B * L) {i,j} J) :
    g i = g j := by
  let c := fun z => g z = g i
  have a : Closed x.m c := fun _ _ z => (Closed.level g i) (group_cut u z)
  have b := project v a ((show Aligned g x.B from u.contact).split (Closed.level g i)) d
  have w := local_iso v a
  have e := even_before (keep_alt c (v.alt (Span.all V))) w b
  obtain ⟨D,f⟩ := (w.map (coord_plane (within c (J ∆ {i,j})))).chart
  have y := test_parity v a k.only d.1 f
  by_contra n
  have s : within c {i,j} = {i} := by
    ext z; simp only [mem_within,mem_insert,mem_singleton,c]
    exact ⟨fun h => h.1.resolve_right fun t => n (t ▸ h.2.symm),
      fun t => ⟨.inl t,congrArg g t⟩⟩
  rw [e _ f,s,card_singleton] at y
  contradiction

theorem neutral (v : Cache P Y All x L) (a : Closed x.m c)
    (b : Split c c x.B)
    (d : Admits P (slide x.B * L) t J) (z : ∀ i ∈ t, ¬c i) :
    0 ≤ fee c P J := by
  have h := project v a b d
  rw [within_xor,within_away _ _ z,show within c J ∆ ∅ = within c J by simp] at h
  have s := slide_preserves (keep_alt c (v.alt (Span.all V)))
    (Allowed.of_respects (C:=c) (v.allowed (Span.all V))).kept
  have u : Budget (part (lift c) L) (within c J) x.q (fee c P J) :=
    fun _ h => (allowed_even v a d.1 h).1
  exact (u.push (local_iso v a) s).empty h

theorem local_charge (v : Cache P Y All x L) (u : Place x g)
    (k : PairAt P.mate i j) (d : Admits P (slide x.B * L) {i,j} J) :
    fee (fun z => g z = g i) P J ≤ charges P J := by
  let c := fun z => g z = g i
  have a : Closed x.m c := fun _ _ z => (Closed.level g i) (group_cut u z)
  have h := neutral v (c:=also c) (fun _ _ e => not_congr (a e))
    ((show Aligned g x.B from u.contact).split (Closed.level g i)).other d
    (by simp [also,c,same_label v u k d])
  rw [← fee_total c]
  exact le_add_of_nonneg_right h

end
end FastLDMI.Tier.WeakPrice
