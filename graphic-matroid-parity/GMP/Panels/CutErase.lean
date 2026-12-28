import GMP.Panels.CutScan

/-!
# Excluding an interval and returning the newly excluded ranks
-/

namespace GMP.Panels.Cuts

open GMP.Cost

abbrev Span := ℕ × ℕ
abbrev Removal := Links × Array ℕ

def erase (z : Links × Span) : Run Removal :=
  Cost.bind (extend z 0 (0 : ℕ)) fun q =>
  let a := q.1.1
  let i := q.1.2.1
  let e := q.1.2.2
  Cost.bind (Cost.read a i 0) fun old =>
  branch (Cost.eq old 0)
    (fun _ =>
      Cost.bind (Cost.size a) fun n =>
      Cost.bind (Cost.add n 1) fun len =>
      Cost.bind (frame (finiteUntil tick) (i,len,(e,i),a,q.2)) fun t =>
      let v := edit (t.2.2.2,t.2.2.1) t.1 t.2.1.2
      ((v.1.2,v.1.1),v.2))
    (fun _ => ret (a,q.2))

variable {K : Type} [Field K] [DecidableEq K]

theorem erase_checked : Checked K erase := by
  certify_cost [Checked.frame (W := ℕ) (Checked.finiteUntil (tick_checked (K := K)))]

variable {a b : Links} {i e k : ℕ} {xs : List ℕ} {U : Finset ℕ}

theorem erase_inactive (off : ¬ Live a i) (e : ℕ) : erase (a,i,e) = ((a,#[]),6) := by
  unfold Live read at off
  simp [erase,Cost.bind,Cost.read,extend,alloc,branch,Cost.eq,off,ret]

def finish (i : ℕ) (p : State) : Removal := (p.2.1.setIfInBounds i p.1.2,p.2.2)

theorem erase_active (on : Live a i) (e : ℕ) :
    let t := run (a.size+1) 0 ((e,i),a,#[])
    erase (a,i,e) = (finish i t.1,t.2+12) := by
  unfold Live read at on
  simp only [erase,Cost.bind,extend,alloc,Cost.read,branch,Cost.eq,on,decide_true,ite_true,
    Cost.size,Cost.add,frame,edit,Cost.write,run,finiteUntil,repeatUntil,finish,
    Array.replicate_zero,Prod.mk.injEq,true_and]
  omega

theorem Crossed.finish (c : Crossed a b xs) (inside : i ∈ xs) (valid : i < a.size)
    (lt : i < k) :
    Crossed a (b.setIfInBounds i k) xs ∧ jump (b.setIfInBounds i k) i = k := by
  have here : i < b.size := valid.trans_eq c.size.symm
  have nonzero : k ≠ 0 := by omega
  have value : read (b.setIfInBounds i k) i = k := by simp [read,Array.setIfInBounds,here]
  refine ⟨⟨Array.size_setIfInBounds.trans c.size,?_,?_⟩,?_⟩
  · intro x m
    by_cases eq : i = x
    · subst x; simpa only [Live,value] using nonzero
    · simpa [Live,read,eq] using c.off x m
  · intro x m
    have eq : i ≠ x := by rintro rfl; contradiction
    simpa [read,eq] using c.other x m
  · simp [jump,Live,value,nonzero]

structure Erased (a : Links) (U : Finset ℕ) (i e : ℕ) (z : Run Removal) : Prop where
  hidden : Hidden a z.1.1 i e
  members : ∀ x, x ∈ z.1.2.toList ↔ Live a x ∧ i ≤ x ∧ x < e
  once : z.1.2.toList.Nodup
  reduced : ∃ V, Sorted z.1.1 V ∧ V.card + z.1.2.size ≤ U.card + 1 ∧
    z.2 + 19*V.card ≤ 19*U.card + 35

theorem Sorted.erase (ok : Sorted a U) (lt : i < e) (bound : e ≤ a.size)
    (laminar : ¬ Live a i → ∀ x, i ≤ x → x < e → ¬ Live a x) :
    Erased a U i e (Cuts.erase (a,i,e)) := by
  by_cases active : Live a i
  · have root := ok.live i (lt.trans_le bound) active
    obtain ⟨xs,k,p⟩ := ok.segment root bound
    have g := p.complete ok root bound
    have endBound := ok.short _ g.endMem
    have visits := g.length
    have len : xs.length < a.size+1 := by omega
    have t := p.run g.nodup (b := a)
      (fun x h => ((g.entries x).mp h).2.2.trans_le bound) (fun _ _ => rfl) len 0 #[]
    have pos := (g.entries i).mpr ⟨root,le_rfl,lt⟩
    obtain ⟨h,eq⟩ := t.change.finish pos (lt.trans_le bound) (lt.trans_le g.stop)
    rw [erase_active active]
    simp only [finish,t.stop]
    refine ⟨h.hidden g ok,?_,?_,remainder U i xs,h.sorted g ok root bound lt eq,?_,?_⟩
    · intro x
      rw [t.array]
      simp only [List.nil_append,visible,List.mem_filter,decide_eq_true_eq,
        g.entries]
      exact ⟨fun l => ⟨l.2,l.1.2⟩,fun l => ⟨⟨ok.live x (l.2.2.trans_le bound) l.1,l.2⟩,l.1⟩⟩
    · rw [t.array]
      exact g.nodup.filter _
    · rw [← Array.length_toList,t.array]
      exact (Nat.add_le_add_left (List.length_filter_le _ _) _).trans g.saved
    · have := t.price
      have := g.saved
      dsimp only
      omega
  · rw [erase_inactive active]
    refine ⟨⟨rfl,?_⟩,?_,by simp,U,ok,by simp,by dsimp only; omega⟩
    · exact fun x _ => ⟨fun l => ⟨l,fun b => laminar active x b.1 b.2 l⟩,And.left⟩
    · intro x
      exact iff_of_false (by simp) (fun l => laminar active x l.2.1 l.2.2 l.1)

end GMP.Panels.Cuts
