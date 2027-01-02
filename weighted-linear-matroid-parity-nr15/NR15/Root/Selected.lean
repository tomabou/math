import NR15.Root.Tint

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag.M1
open NR53 NR53.Skew NR53.Skew.Hubs Matrix Finset Schur NR15.Run DNS DNS.Spine NR53.Front

variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  [Fintype J] [DecidableEq J]
  {K : Matrix I I F} {h : I → I} {S T : Finset I}
  {f : I → F} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
  {L : List (Section I F)} {v : Seed F} {r : Mem F} {Y : Report F}

theorem report_selected {n : ℕ} {addr : Address} {x : Data F}
    {h : Fin n → Fin n} {K : Matrix (Fin n) (Fin n) F} {f : Fin n → F}
    {s : Stars K h} {χ : Fin n → Bool} {p : Fin n → ℤ}
    (w : Index addr n) (a : InputOK (hubs s f) x)
    (r : Graded K χ Bool.not) (z : Graded K p Neg.neg)
    (b : ∃ q, MonoRow χ q f) (d : ∃ q, MonoRow p q f) :
    Selected K h (place addr) f χ p (display addr (steer x)) := by
  obtain ⟨E,g,v⟩ := NR53.Front.steered a
  obtain ⟨L,t,u,i,j,k⟩ := ordered a v (s.neutral _) (s.noInside _)
  obtain ⟨T,q⟩ := run_m1 (p:=g.pin) i u k j (fun _ => g.atPin)
  refine ⟨_,_,q,printed w v a _ t,dark_list w v (rests i j q),?_⟩
  intro l m
  obtain ⟨b',_,rfl⟩ := List.mem_map.mp m
  exact piece_tint r z b d _ g.atPin

theorem selected (a : Spine.Stored K h e χ v) (s : Stars K h)
    (k : Graded K χ Bool.not) (w : ∃ i, MonoRow χ i f) (d : ∀ i, r (e i) = f i)
    (k₁ : Graded K p Neg.neg) (w₁ : ∃ i, MonoRow p i f) :
    Selected K h e f χ p (process (v,r)) := by
  have t := join_all _ a.parts a.inj
  obtain ⟨E,v₀⟩ := reindex t a.inj
  let u := fun i => E.symm (h (E i))
  have o : Align E h u := fun i => E.apply_symm_apply _
  have b := numbered_ok t
  have y (i : Fin (deck v).1) : i.val < (parcel v).1.1.1 ↔ χ (E i) = true := by
    rw [join_lt _ a.parts a.inj i.isLt (show (deck v).2 i.val = e (E i) from congrFun v₀ i)]
    simp [dark]
  have l : (parcel v).1.1.1 ≤ (deck v).1 := by rw [deck,join,Stack.cat_len]; omega
  obtain ⟨i,x⟩ := w
  obtain ⟨j,z⟩ := w₁
  have q := report_selected b (rows_ok a s k ⟨i,x⟩ d o b v₀ l y)
    (k.sub E) (k₁.sub E) ⟨i,fun a => x _⟩ ⟨j,fun a => z _⟩
  rw [v₀] at q
  exact o.selected q

end NR15.Root.Flag.M1
