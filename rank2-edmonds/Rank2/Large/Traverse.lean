import Rank2.Large.Recur

/-! Correctness, total work, and peak arithmetic height of one
complete search. The response to a pending trace uses the equations
of the same forward pass. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Site
open Matrix Finset Module Run Code Scheme Reporter LevelKernels Layers Bank

variable {d m a b h k s l n w H G v f q : ℕ} {I J K O B : Type} [Field K] [DecidableEq K]
  [Fintype I] [Online.Address I] [Fintype J] [Online.Address J] [Fintype O] [Online.Address O] [Fintype B] [Online.Address B]
  [DecidableEq I] [DecidableEq J] [DecidableEq B]
  {g : Gauge K} {p : Zones (Fin m)} {e : Epoch m J K}
  {α : Site m I J} {x : Snapshot α K} {z : Fin d → K}
  {P Z : Matrix (Line m) (Line m) K} {L : Matrix O (Line m) K}
  {u : LevelKernels d m a s (AddrSet (Line m) I)}
  {C : Batches m B k} {F : Labels B m} {Y : B → Finset J}
  {y : Layers B (AddrSet (Line m) I) K m s q}

set_option maxHeartbeats 1000000 in
theorem recur_ok (k' : Scheme n w H G) (hs : Reach.Structure)
    (hr : u.Ready g b v z (raw x.C x.L))
    (hf : Capacity u n w p e x Z L g f h l v)
    (hb : Available C n p x F Y P Z g v)
    (hy : Layers.Sound g u.N v (raw x.C x.L) p (C.registry p α) e y) :
    ∃ y' A o, Grows y y' ∧ Layers.Sound g u.N v (raw x.C x.L) p (C.registry p α) e y' ∧
      Solved p L x.center e.rhs Z (common y') A o ∧ Priced g q (width u n H G b h q) A o ∧
      Flow.Holds (recur k' u α C p Y O (masks y) F) (height g)
        (tape y,x.job L z P) (tape y',A) (masks y',o)
        (spent u w k f (C.registry p α) y y') (wall u n H G b h v q) := by
  induction y generalizing F P Z e with
  | nil =>
    refine ⟨.nil,0,.pass,.nil,hy,Or.inl ⟨rfl,?_⟩,trivial,?_⟩
    · rw [common]; exact le_top
    · exact recur_nil k' u α C p Y O F (C.registry p α) g _ b h v f
  | @cons q t y ih =>
    rw [Layers.Sound] at hy
    obtain ⟨r,o,hg,h₁,h₂,h₃,h₄⟩ := runAll_ok k' hs hr hf hb hy.1 hy.2.1
    have hy' := hy.2.2.advance hg.sub
    have hw := front_ok (r := t) (t := r) (x := x) (P := P) (L := L) (z := z) h₄ y
    have hm := wall_mono u n H G b h v q
    have ht₁ : blockPeak u b h v n H G ≤ wall u n H G b h v q := by
      unfold wall; omega
    have ht₂ : retryPeak u n H G b h (width u n H G b h q) ≤ wall u n H G b h v q := by
      unfold wall; omega
    rw [masks,recur]
    cases o with
    | some pair =>
      obtain ⟨i,j⟩ := pair
      obtain ⟨A,o,ho,hp,h₅⟩ := seed_ok k' hs hr.alphabet hf hb (i := i) (j := j) h₃ q
        (common (Series.cons r y))
      let st := tape (Series.cons r y)
      have hs' := (h₅.right (C := Tape B (AddrSet (Line m) I) m s (q+1)) st).map
        (fun o => (Series.cons r.J (masks y),o))
      refine ⟨.cons r y,A,o,.cons hg (.refl _),?_,ho,hp,?_⟩
      · rw [Layers.Sound]; exact ⟨h₁,h₂,hy'⟩
      · refine Flow.Holds.weaken (Flow.Holds.bind hw hs') ?_ (by omega)
        rw [spent,Nat.succ_mul (q+1),Layers.tally,Layers.tally_self]
        unfold perLevel
        omega
    | none =>
      have hc : ∀ i, Credit p x.center e.rhs Z L r.V i := fun i => h₃ i (mem_univ _)
      have hf' := hf.next h₁ h₂ hc
      have hb' := hb.roomOnly.next h₁
      obtain ⟨y',A',o',hg',hy₁,ho',hp',h₅⟩ := ih hf' hb' hy'
      have hl := Credit.whole hf.survey.valid h₁.chart.choose_spec h₁.divide hc
      obtain ⟨A,o,ho,hp,h₆⟩ := resume_ok k' hs hr.alphabet hf hb hc
        h₁.chart.choose_spec.ann hl ho' hp'
      have hd := through_ok (v := y) (v' := y') (t := r) (x := x) (L := L) (z := z)
        (A := A') h₅ P
      let st := tape (Series.cons r y')
      have hs' := (h₆.right (C := Tape B (AddrSet (Line m) I) m s (q+1)) st).map
        (fun o => (Series.cons r.J (masks y'),o))
      have hn := Flow.Holds.bind hd
        (f := fun r' => ((resume k' u α C p F Y O r'.2).right _).map fun o =>
          (Series.cons r.J r'.1,o)) hs'
      rw [width_next]
      refine ⟨.cons r y',A,o,.cons hg hg',?_,ho,hp,?_⟩
      · rw [Layers.Sound]; exact ⟨h₁,h₂,hy₁⟩
      · refine Flow.Holds.weaken (Flow.Holds.bind hw hn) ?_ (by omega)
        unfold spent
        rw [Nat.succ_mul (q+1),Layers.tally]
        unfold perLevel
        omega

end Rank2.Large.Site
