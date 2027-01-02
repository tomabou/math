import NR53.EgretCode

/-! Sparse indexed writes. A read returns the original entry only when no listed write targets it, or a value from a listed write. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front.Look.ScanEnv
open Finset Reserve Alarm OrderTree Reserve.Splice Reserve.Bundle Reserve.Head
open Skew Skew.Hubs Wedge Skew.Hubs.Delayed Scope
open Stages Phys Phys.Bands Activity Pilot
variable {F X : Type} [Field F] [DecidableEq F] {n : ℕ} {U H : Type} [Fintype U]
  {D : Family F (Fin n) U} {R : Hubs D H} {x : Cabinet F} {P : H → FamilyOut F (Fin n)}
  {w : Look R x P} {c : w.ScanEnv} {u v z : c.Place} {i : Fin n} {K C k t τ b e l j r m : ℕ}
variable {α κ α' : ℕ} {g : OrderTree.Log.Book}
open Reserve.Panel
variable {s : Pause F} {d₀ : Delayed.Desk F w.peel.Tops (Fin n)} {T : Finset ℕ}
  {q : Reserve.Index} {a : c.Place} {t₄ e₄ j₄ m₄ : ℕ}
variable (y : Look w.peel.hubs (hopBack x) w.peel.parts)
open Skew.Hubs.EndTime Wedge.Ladder Reserve.Recall Skew.Hubs.Guide Classical
open Reserve.Strand
variable {tips : Mem ℕ} {roots src : Ids} {i' : Fin n}
variable {S₁ : Mem ℕ} {p₉ : ℕ → ℕ × ℕ} {k₉ a₉ : ℕ}

def scatterSlot (a : Mem ℕ) (p : ℕ → ℕ × ℕ) (d : Ids) :=
  NR53.Tape.fold (fun z i => store z (p i).1 (p i).2) a d

theorem scatter_cases (a : Mem ℕ) (p : ℕ → ℕ × ℕ) (d : Ids) (k : ℕ) :
    ((∀ i, Reserve.occurs d i → (p i).1 ≠ k) ∧ scatterSlot a p d k = a k) ∨
     ∃ i, Reserve.occurs d i ∧ (p i).1 = k ∧ scatterSlot a p d k = (p i).2 := by
  obtain ⟨n,v⟩ := d
  induction n with
  | zero => exact .inl ⟨fun i h => by simp [Reserve.occurs] at h,rfl⟩
  | succ n ih =>
    have sub : ∀ i, Reserve.occurs (n,v) i → Reserve.occurs (n+1,v) i := by
      rintro i ⟨j,t,e⟩
      exact ⟨j,Nat.lt_succ_of_lt t,e⟩
    have z : scatterSlot a p (n+1,v) k =
        store (scatterSlot a p (n,v)) (p (v n)).1 (p (v n)).2 k := rfl
    rw [z]
    by_cases b : (p (v n)).1 = k
    · exact .inr ⟨v n,⟨n,Nat.lt_succ_self _,rfl⟩,b,by rw [← b,store_same]⟩
    rw [store_other _ _ (Ne.symm b)]
    rcases ih with ⟨q,e⟩|⟨i,h,m,r⟩
    · refine .inl ⟨?_,e⟩
      rintro i ⟨j,t,rfl⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ t) with rfl|u
      · exact b
      exact q _ ⟨j,u,rfl⟩
    exact .inr ⟨i,sub _ h,m,r⟩

/-! Useful read laws even when indices repeat. -/
theorem scatter_away (a : Mem ℕ)
    (h : ∀ i, Reserve.occurs src i → (p₉ i).1 ≠ k₉) :
    scatterSlot a p₉ src k₉ = a k₉ := by
  rcases scatter_cases a p₉ src k₉ with ⟨_,e⟩|⟨i,u,t,_⟩
  · exact e
  exact (h i u t).elim

theorem scatter_hit (a : Mem ℕ) (h : Reserve.occurs src k₉)
    (e : (p₉ k₉).1 = a₉)
    (u : ∀ i, Reserve.occurs src i → (p₉ i).1 = a₉ → i = k₉) :
    scatterSlot a p₉ src a₉ = (p₉ k₉).2 := by
  rcases scatter_cases a p₉ src a₉ with ⟨z,_⟩|⟨i,b,t,v⟩
  · exact (z k₉ h e).elim
  rwa [u i b t] at v

/-! The loop computes its index and value together once per write and pays the per-entry cost. -/
theorem paid_scatterSlot {I : Type*} {r : I → X} {T U : I → ℝ}
    {z : I → Mem ℕ} {D : I → Ids} {p : I → ℕ → ℕ × ℕ}
    (a : Paid F r z T) (d : Paid F r D T)
    (h : Budget T) (v : Budget U) (b : ∀ i, ((D i).1:ℝ)*U i ≤ T i)
    (g : Paid F (fun j : I × ℕ => (r j.1,j.2)) (fun j => p j.1 j.2) (fun j => U j.1)) :
    Paid F r (fun i => scatterSlot (z i) (p i) (D i)) T := by
  apply NR53.Tape.paid_fold (f:=fun i s j => store s (p i j).1 (p i j).2) h v d a b
  let J := I × Mem ℕ × ℕ
  have t := Paid.input (F:=F) (T:=fun j : J => U j.1)
    (a:=fun j : J => (r j.1,j.2.1,j.2.2))
  have y := (t.fst.pair t.snd.snd).seq (g.pull fun j : J => (j.1,j.2.2))
  exact (t.snd.fst.pair y).thenFixed (Fixed.left.put Fixed.right.fst Fixed.right.snd)
    (fun j => v j.1)

end NR53.Front.Look.ScanEnv
