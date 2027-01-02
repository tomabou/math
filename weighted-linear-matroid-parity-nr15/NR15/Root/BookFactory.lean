import NR15.Root.DeviceQuery

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

theorem window (l n : ℕ) (v : Mem ℕ)
    (a : ∀ i ∈ S, l ≤ i ∧ i < l+n)
    (b : ∀ j ≤ n, Last S (l+j) (v (l+j))) :
    Windows S (l,l+n,v) := by
  intro i
  change Last S i (if i < l then 0 else v (min i (l+n)))
  by_cases m : i < l
  · rw [ite_eq_left m]
    exact ⟨fun e => False.elim (e rfl),
      fun j t k => False.elim (((a _ t).1.trans_lt (k.trans m)).false)⟩
  rw [ite_eq_right m]
  have q := b (min i (l+n)-l) (by omega)
  rw [Nat.add_sub_of_le (by omega : l ≤ min i (l+n))] at q
  exact ⟨fun e => ⟨(q.found e).1,(q.found e).2.trans_le (min_le_left ..)⟩,
    fun j t k => q.later _ t (lt_min k (a j t).2)⟩

theorem Last.push (m : 0 ∉ S) (p : Last S n i) (a : Bool) (u : a = true ↔ n ∈ S) :
    Last S (n+1) (if a then n else i) := by
  split
  next h => exact ⟨fun _ => ⟨u.mp h,Nat.lt_succ_self _⟩,fun _ _ e => Nat.le_of_lt_succ e⟩
  next h =>
    exact ⟨fun e => ⟨(p.found e).1,(p.found e).2.trans (Nat.lt_succ_self _)⟩,
      fun j r l => p.later _ r (lt_of_le_of_ne (Nat.le_of_lt_succ l)
        fun e => h (u.mpr (e ▸ r)))⟩

variable {P : Type}

def addRow (f : P × ℕ → Bool) (x : ((P × ℕ) × ℕ) × Mem ℕ) :=
  let i := x.1.1.2 + x.1.2
  store x.2 (i+1) (if f (x.1.1.1,i) then i else x.2 i)

def factory (f : P × ℕ → Bool) (p : Fixed F f) : Job F (P × ℕ × ℕ) Page :=
  let t := Job.step (F:=F) (addRow f) (by unfold addRow; circuit)
  (((t.cycle).along (fun x => (((x.1,x.2.1),x.2.2),fun _ => 0)) (by circuit))).seq
    (Job.step (fun z => ((z.1.2.1,z.1.2.1+z.1.2.2,z.2),initial)) (by circuit))

theorem construct {f : P × ℕ → Bool} {p : Fixed F f} (x : P)
    (a : ∀ i ∈ S, l ≤ i ∧ i < l+n) (r : ∀ i, l ≤ i → i < l+n → (f (x,i) = true ↔ i ∈ S))
    (m : 0 ∉ S) (e : l+n < 2^h) (v : ℕ → ℕ) :
    ∃ b, (factory f p).Runs (x,l,n) b (n+1) ∧ Survey S h v b S.card := by
  let t := Job.step (F:=F) (addRow f) (by unfold addRow; circuit)
  have aux (k) (u : k ≤ n) : ∃ w, Job.Trace t (x,l) (fun _ => 0) k w (k+1) ∧
      ∀ j ≤ k, Last S (l+j) (w (l+j)) := by
    induction k with
    | zero =>
      exact ⟨_,.nil,fun j d => ⟨fun e => False.elim (e rfl),fun i q z => by
        have b := (a _ q).1; omega⟩⟩
    | succ k ih =>
      obtain ⟨w,b,c⟩ := ih (by omega)
      refine ⟨_,b.push (show t.Runs (((x,l),k),w) (addRow f (((x,l),k),w)) 1 from
        ⟨rfl,by decide⟩),?_⟩
      intro i d
      by_cases o : i = k+1
      · subst i
        simpa only [addRow,store,Nat.add_succ,ite_true] using
          (c k le_rfl).push m (f (x,l+k)) (r _ (by omega) (by omega))
      simp only [addRow,store,ite_eq_right (show l+i ≠ l+k+1 by omega)]
      exact c i (by omega)
  obtain ⟨w,b,c⟩ := aux n le_rfl
  have d : S.card ≤ l+n :=
    (card_le_card (show S ⊆ range (l+n) from fun _ m => mem_range.mpr (a _ m).2)).trans_eq
      (card_range _)
  refine ⟨((l,l+n,w),initial),⟨(_,w),⟨rfl,b.run⟩,⟨rfl,Nat.succ_pos _⟩⟩,
    ⟨window _ _ _ a c,d,id,quiet v (d.trans_lt e) m,?_⟩⟩
  simp [capacity,leaders]

end NR15.Root.Index
