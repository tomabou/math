import NR15.Flag.DyadList
import NR15.Root.Enumeration

/-! Filter a sparse list by its global address without changing order. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Trim
open NR53 NR15.Run NR15.Root.DNS NR15.Root.DNS.RangeCheck Finset
variable {F : Type} [Field F] [DecidableEq F]
    {a b c i j k l t m n w h : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {ι : Type*} {T : ι → ℝ}
    {S : Finset ℕ}
abbrev Input := Ids × Mem Bool
variable {x : Input}

def positions (z : Input) := enumerate (fun i => z.2 (z.1.2 i)) z.1.1
def pick (z : Input) : Ids :=
  ((positions z).1,tab 0 (positions z).1 (z.1.2 ∘ (positions z).2))

variable {z : Input}

theorem traces (u : i < (pick z).1) : (pick z).2 i = z.1.2 ((positions z).2 i) :=
  tab_in _ _ u

theorem true_at (u : i < (pick z).1) : (positions z).2 i < z.1.1 ∧ z.2 ((pick z).2 i) = true := by
  obtain ⟨v,e⟩ := (enumerate_spec (fun i => z.2 (z.1.2 i)) z.1.1).valid i u
  rw [traces u]
  exact ⟨v,e⟩

theorem brought (u : i < z.1.1) (v : z.2 (z.1.2 i) = true) :
    ∃ j < (pick z).1, (pick z).2 j = z.1.2 i := by
  obtain ⟨j,w,p⟩ := (enumerate_spec (fun i => z.2 (z.1.2 i)) z.1.1).all _ u v
  exact ⟨j,w,(traces (z:=z) w).trans (congrArg _ p)⟩

theorem earlier (d : i < j) (u : j < (pick z).1) :
    (positions z).2 i < (positions z).2 j :=
  Postorder.Split.Pages.enum_lt (fun i => z.2 (z.1.2 i)) z.1.1 d u


theorem below (u : i < (pick z).1) : i ≤ (positions z).2 i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (earlier (by omega) u))

theorem size (z : Input) : (pick z).1 ≤ z.1.1 := by
  by_contra! e
  exact Nat.not_lt_of_ge (below e) (true_at e).1

theorem inject (e : Set.InjOn z.1.2 (range z.1.1)) :
    Set.InjOn (pick z).2 (range (pick z).1) := by
  intro a ha b hb p
  have u := mem_range.mp ha
  have v := mem_range.mp hb
  rw [traces u,traces v] at p
  have q := e (mem_range.mpr (true_at u).1) (mem_range.mpr (true_at v).1) p
  rcases lt_trichotomy a b with r|r|r
  · exact False.elim ((earlier r v).ne q)
  · exact r
  · exact False.elim ((earlier r u).ne q.symm)



theorem lists (q : Stack.Lists z.1 S) : Stack.Lists (pick z) (S.filter (fun i => z.2 i)) := by
  have e : support (pick z) = S.filter (fun i => z.2 i) := by
    ext i
    constructor
    · intro u
      obtain ⟨j,m,rfl⟩ := mem_image.mp u
      have v := mem_range.mp m
      exact mem_filter.mpr ⟨(traces v).symm ▸ q.get (true_at v).1,(true_at v).2⟩
    intro u
    obtain ⟨h,b⟩ := mem_filter.mp u
    obtain ⟨j,m,rfl⟩ := q.exists h
    obtain ⟨k,s,g⟩ := brought (z:=z) m b
    exact mem_image.mpr ⟨k,mem_range.mpr s,g⟩
  refine ⟨e,?_⟩
  rw [← e,support,card_image_iff.mpr (inject q.inj),card_range]

theorem paid_pick {a : ι → Input}
    (b : Budget T) (u : ∀ i, ((a i).1.1:ℝ) ≤ T i) :
    Paid F a (pick ∘ a) T := by
  have e : Paid F a (positions ∘ a) T := Fixed.enumerate
    Fixed.var.fst.fst (Fixed.var.fst.snd.get (Fixed.var.fst.fst.snd.get Fixed.var.snd)) a b u
  let z := fun i => (a i, positions (a i))
  have v := Fixed.var (F:=F) (X:=(Input × Ids) × ℕ)
  have q := Fixed.var.snd.fst.payTab (Fixed.num 0)
    (v.fst.fst.fst.snd.get (v.fst.snd.snd.get v.snd)) z b
    (fun i => (Nat.cast_le.mpr (size _)).trans (u i))
  exact e.fst.pair ((Paid.input.pair e).seq q)

end NR15.Flag.Trim
