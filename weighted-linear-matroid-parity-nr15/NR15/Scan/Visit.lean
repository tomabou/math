import NR15.Scan.Choices

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Scan

open NR53 NR53.Front
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {X Y : Type}
  {T : ι → ℝ} {i j k l n m h b p q : ℕ} {a : Desk F} {x : Front.Data F}
  {z : Front.Job F} {u v : Mem ℕ} {r : Mem Bool} {s : Ids}
variable {σ : Mem ℕ} {b₀ : Info} {a₀ : ℕ × ℕ × F}

variable {A : ι → Front.Job F} {P : ι → Mem ℕ} {H : ι → ℕ}

def active (z : Front.Job F) := eligible z.1.1 z.1.2 (point z)

def span (x : Front.Data F) (h : ℕ) (σ : Mem ℕ) (i : ℕ) := (batch x h σ i).1

structure Valid (σ : Mem ℕ) (h : ℕ) (z : Front.Job F) : Prop where
  fit : Fit z.1.1 h σ
  flat : Scan.flat z.1.1 σ z.1.2
  pos : point z < z.1.1.1.1
  nonzero : active z → Scan.nonzero z

theorem valid (g : Fit x h σ) (p : Sound x) (q : k < count x) :
    Valid σ h (jobs x k (course x k)) :=
  ⟨g,course_flat g q.le,Nat.mod_lt k (Nat.pos_of_ne_zero fun e => by simp [count,e] at q),
    p.active k q⟩

set_option maxHeartbeats 190000 in
theorem pay_changed (b : Budget T) (g : ∀ i, Valid (P i) (H i) (A i))
    (q : ∀ i, active (A i))
    (l : ∀ i, (span (A i).1.1 (H i) (P i) (point (A i)):ℝ) ≤ T i) :
    Paid F (fun i => offered (P i) (H i) (A i))
      (fun i => down (A i).1.1 (P i) (Front.write (A i) (info (A i)))) T := by
  have w : ∀ i, ((order (P i) (H i) (A i)).2.1:ℝ) ≤ T i := l
  refine ((pay_order (A:=A) (P:=P) (H:=H) b).seq
    (paid_record (fun i => order (P i) (H i) (A i)) b w)).congr ?_
  intro i
  have r := g i
  change record (raw (P i) (A i)) (batch (A i).1.1 (H i) (P i) (point (A i)))
    (sparse _ (unpack (raw (P i) (A i)))) = _
  rw [r.fit.unpack_raw r.flat,r.fit.record r.flat r.pos]
  exact congrArg (down (A i).1.1 (P i)) (r.fit.identical (r.nonzero (q i)))

set_option maxHeartbeats 190000 in
theorem pay_visit (b : Budget T) (g : ∀ i, Valid (P i) (H i) (A i))
    (q : ∀ i, active (A i) → (span (A i).1.1 (H i) (P i) (point (A i)):ℝ) ≤ T i) :
    Paid F (fun i => offered (P i) (H i) (A i))
      (fun i => down (A i).1.1 (P i) (visit (A i))) T := by
  let t := fun i => offered (P i) (H i) (A i)
  have y := Fixed.var (F:=F) (X:=Issue F × ℕ × Lists4)
  have a : Paid F t (fun i => active (A i)) T := by
    exact ((fix_eligible y.fst).paid _ b).congr (fun i => by
      change eligible _ (unpack (raw (P i) (A i))).1.2 _ = _
      rw [(g i).fit.unpack_raw (g i).flat];rfl)
  have w : Paid F t (fun i => if active (A i) then down (A i).1.1 (P i)
      (Front.write (A i) (info (A i))) else down (A i).1.1 (P i) (A i).1.2) T := by
    refine Paid.choose (b:=fun i => down (A i).1.1 (P i) (Front.write (A i) (info (A i))))
      (d:=fun i => down (A i).1.1 (P i) (A i).1.2) b a ?_ ?_
    · exact pay_changed (ι:={i // active (A i) = true}) (T:=fun i => T i.val) (A:=fun i => A i.val) (P:=fun i => P i.val) (H:=fun i => H i.val)
        (fun i => b i.val) (fun i => g i.val) (fun i => i.property) (fun i => q i.val i.property)
    exact y.fst.snd.fst.snd.paid (fun i : {i // active (A i) = false} => t i.val) (fun i => b i.val)
  apply w.congr
  intro i
  unfold active visit
  split <;> rfl


end NR15.Scan
