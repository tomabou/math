import NR15.Root.MdBroad
import NR15.Tier.WqOrder
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Weave
open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Fold
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Phys.Bands NR53.Branched.Reduce NR53.Branched.Reduce.Peel
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m t o i k : ℕ}
  {Q : FamilyOut F (Fin n)} {c : Upper (Fin n)}
  {π p s : Fin n → ℤ} {ρ : Fin n → Fin n} {χ : Fin n → Bool} {r : Bool}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {V : Grid F} {K H : Form F (Fin n → F)}
  {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {a b : Slip F (Fin n)} {X Y : List (Slip F (Fin n))} {L : Set (Fin n)}
  {lit : Mem Bool} 

open NR15.Root.Mid NR53.Branched.Refill NR53.Branched.Restitch
open NR53.Wedge.Spin.Crop NR53.Wedge.Spin.Deferred.Ledger.Masks
open NR53.Repair.Actual
variable {e : Fin m ↪ Fin n} {a₀ : Refill.File F}

def positions (s : Script) (e : Fin m ↪ Fin n) (k : ℕ) (i : Fin m) :=
  (Heavy.prefixAt n (masks s.1) k).2.1 (e i).val

section
variable {s : Script} {x : Grid F} {h₀ : Refill.File F}
theorem better (r : Script.Inked s x h₀ e L) (sz : s.1.span = n)
    (p : ∀ i, e i ∈ L → h₀.table.2 i.val = s.prices (e i).val) :
    Vote.Better h₀ m (positions s e) := by
  have u (k) (h : k ≤ h₀.count) : Restitch.Synced h₀ (s.session n x) e L k := by
    induction k with
    | zero =>
      intro i a
      exact ⟨p i a,iff_of_false id Bool.false_ne_true⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := r.step k h
      exact b.advance r.room (ih (Nat.le_of_succ_le h))
  intro k h j a i mem d v
  obtain ⟨a₀,b⟩ := r.step k h
  have eq : j = a₀ := Fin.ext (a.symm.trans b.pin)
  subst j
  have z₀ := u k h.le
  have r₀ := z₀ i (b.inner _ ((b.area i).mp mem))
  have q₀ := z₀ a₀ (b.inner _ ((b.area a₀).mp b.held))
  have y₀ := b.step i mem (r₀.1.symm.trans (d.trans q₀.1)) v
  let head := fun i => (Replace.Adaptive.guides (s.input n x) k).2 (e i).val
  change Heavy.score n (s.1.allBids k (e i).val) (head i) ≤
    Heavy.score n (s.1.allBids k (e a₀).val) (head a₀) at y₀
  have a₁ : s.1.allBids k = Heavy.bids n (Heavy.prefixAt n (masks s.1) k) := by
    rw [Sheet.allBids,sz,Heavy.stored (h.trans_eq r.length)]
  rw [a₁] at y₀
  have key := Heavy.compare (Heavy.order n (masks s.1) k)
    (e i).isLt (e a₀).isLt y₀
  rw [r.extent_at h.le,r.extent_at h.le] at key

  refine ⟨key.1,fun eq => ⟨fun hi => q₀.2.mpr ((key.2 eq).1 (r₀.2.mp hi)),fun hh => ?_⟩⟩
  have u := Vote.prio (Heavy.order n (masks s.1) k)
    (e i).isLt (e a₀).isLt y₀
  rw [r.extent_at h.le,r.extent_at h.le] at u
  exact u eq (Bool.eq_iff_iff.mpr (r₀.2.symm.trans (hh.trans q₀.2)))

theorem late (r : Script.Inked s x h₀ e L) (h : k < h₀.count) (i : Fin m) :
    Heavy.late (masks s.1 k) (Heavy.size n (masks s.1 k))
      (Heavy.prefixAt n (masks s.1) k) (e i).val = true ↔ LateAt h₀ m k i := by
  obtain ⟨a,b⟩ := r.step k h
  have eq (i : Fin m) : masks s.1 k (e i).val = true ↔ Selected h₀ m k i := (b.area i).symm
  have c : Heavy.size n (masks s.1 k) = {i | Selected h₀ m k i}.ncard :=
    Heavy.count (e:=e) e.injective eq (fun j h => r.room (b.inner j h))
  simp only [Heavy.late,Bool.and_eq_true,eq,c,decide_eq_true_eq,r.extent_at h.le,LateAt]

theorem order (r : Script.Inked s x h₀ e L)
    (z : Vote.Better h₀ m (positions s e)) : Ordering h₀ m (positions s e) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro o _ i j h
    exact e.injective ((Heavy.order n (masks s.1) o).inj h)
  · intro o v i j h t
    exact Heavy.prior (Heavy.order n (masks s.1) o) (q:=masks s.1 o)
      (e i).isLt (e j).isLt (Bool.eq_iff_iff.mpr
        ((late r v i).trans (h.trans (late r v j).symm))) t
  · intro o v i j h t
    exact Heavy.behind (Heavy.order n (masks s.1) o) (q:=masks s.1 o)
      (e i).isLt (e j).isLt
      (Bool.eq_false_iff.mpr (mt (late r v i).mp h)) ((late r v j).mpr t)
  intro k h j a i mem d v
  have b := z k h j a i mem d v
  exact ⟨b.1,fun e => ⟨(b.2 e).1,fun f => (b.2 e).2 (iff_of_false (mt (b.2 e).1 f) f)⟩⟩

local notation "idn" => (Function.Embedding.refl (Fin n))

theorem vote_eq (u : a₀.tape = s.refreshed n x) (h : k ≤ a₀.count) :
    Vote.rank a₀ n k = positions s idn k := by
  have m : (Heavy.prefixAt n (masksOf a₀.tape) k) = Heavy.prefixAt n (masks s.1) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have f : k < s.count := (show k < a₀.count from h).trans_eq (congrArg Prod.fst u)
      have e₁ : masksOf a₀.tape k = masks s.1 k := by
        rw [u,masksOf,tab_in _ _ (show k < (s.refreshed n x).1 from f)]
        exact congrArg (fun z => z.2.2.2.2) (Script.flags (n:=n) (x:=x) f)
      rw [Heavy.prefixAt,Heavy.prefixAt,e₁,ih (Nat.le_of_succ_le h)]
  funext i
  exact congrArg (fun v => v.2.1 i.val) m
end

local notation "idn" => (Function.Embedding.refl (Fin n))
variable [NeZero n] {d : Script}

theorem self_slots (u : a₀.tape = μ) :
    Slots idn (orderTag n μ) (Refill.tag a₀ n) := by
  subst μ
  exact ⟨rfl,fun _ _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ h => h,
    fun _ _ _ => rfl⟩

theorem names (w : Upper.Kept (orderTag n μ).Known r 0 c ρ π p s Q A₀)
    (d : μ.1 = c.nodes) (u : a₀.tape = μ) (k) (h : k < a₀.count) :
    (a₀.flags k).1 = (Old.pin n a₀.tape k).val := by
  subst μ
  obtain ⟨i,b,_⟩ := w.taped.span.active k (Nat.zero_le _) (by rwa [zero_add,← d])
  have m : (a₀.tape.2.1.2 k).1 = i.val := b
  have t : (a₀.tape.2.1.2 k).1 < n := m.trans_lt i.isLt
  rw [Old.pin,dif_pos t]

def Rated (n : ℕ) [NeZero n] (μ : Replace.Packet F) (L : Set (Fin n)) (π : Fin n → ℤ) :=
  ∀ a₀ : Refill.File F, a₀.tape = μ → (∀ i ∈ L, a₀.table.2 i.val = π i) → Vote.Rated a₀ n

theorem rated (w : Upper.Kept (orderTag n μ).Known r 0 c ρ π p s Q A₀)
    (d : μ.1 = c.nodes) (x : Played (orderTag n μ) c.zone π) : Rated n μ c.zone π := by
  intro a u y
  have t := self_slots (n:=n) u
  have r : c.zone ⊆ Set.range idn := fun i _ => ⟨i,rfl⟩
  refine ⟨?_,?_,names w d u⟩
  · unfold Vote.rank
    rw [u]
    exact x.ordering t r (fun i h => y i h)
  · unfold Vote.rank
    rw [u]
    exact Vote.better x t r (fun i h => y i h)

theorem thaw_rate (w : Upper.Kept (WrittenAt (d.session n V)) r 0 c ρ π p s Q A₀)
    (num : d.count = c.nodes) (sz : d.width = n)
    (fees : ∀ i : Fin n, d.prices i.val = π i) :
    Rated n (d.refreshed n V) c.zone π := by
  intro a u y
  have v := self_slots (n:=n) u
  have i : Script.Inked d V a idn c.zone := by
    refine ⟨v.length,fun i _ => ⟨i,rfl⟩,fun k h =>
      Script.pass v (fun i _ => ⟨i,rfl⟩) (shown_upper w.taped (Nat.zero_le _) ?_)⟩
    rw [zero_add,← num]
    exact h.trans_eq v.length
  have g := better i sz (fun j h => (y _ h).trans (fees _).symm)
  have z := order i g
  have r {k : ℕ} (h : k ≤ a.count) := vote_eq u h
  have b : Vote.Better a n (Vote.rank a n) := by
    intro k h j a i v w q
    rw [r h.le]
    exact g k h j a i v w q
  refine ⟨⟨?_,?_,?_,?_⟩,b,names (Script.upper_again w) num u⟩
  · intro k h;rw [r h];exact z.inj k h
  · intro k h;rw [r h.le,r h];exact z.same k h
  · intro k h;rw [r h];exact z.later k h
  · intro k h;rw [r h.le];exact z.best k h

end NR15.Root.Weave
