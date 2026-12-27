import GeneralMatching.Visit.ExposeCode

/-!
一増加の残り費用。外側以外の節点は子数を含めて数え、まだ走査して
いない葉には次数分を残す。原辺予約を捨てる費用は予約数から差し引く。
-/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def hidden (F : Tree) (s : Paint) := F.I.filter fun i => ¬ seen F s i

def burden (F : Tree) (s : Paint) := ∑ i ∈ hidden F s, ((F.C i).card+1)
def structural (F : Tree) (s : Paint) := 4*burden F s + F.R.card
def left (F : Tree) (G : Network) (s : Paint) := amount G (G.V \ lit F s)
def units (n : ℕ) (F : Tree) (G : Network) (s : Paint) (q : Diary) :=
  structural F s + 2*left F G s + volume n q

structure Shrinks (F : Tree) (s : Paint) (H : Tree) (s' : Paint) : Prop where
  sub : hidden H s' ⊆ hidden F s
  same : ∀ i ∈ hidden H s', H.C i = F.C i

def Pays (F : Tree) (s : Paint) (H : Tree) (s' : Paint) (S : Nodes) (k : ℕ) :=
  3*structural H s' + (k+S.card+1) ≤ 3*structural F s

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l r : List ℕ} {p : Ports}

variable {q q' : Diary}

@[simp] theorem mem_hidden : i ∈ hidden F s ↔ i ∈ F.I ∧ ¬seen F s i := mem_filter

theorem hidden_sub (F : Tree) (s : Paint) : hidden F s ⊆ F.I := filter_subset ..

theorem burden_le (F : Tree) (s : Paint) : burden F s ≤ 2*F.I.card := by
  have le := sum_le_sum_of_subset (f:=fun i => (F.C i).card+1) (hidden_sub F s)
  have b := F.child_total
  rw [sum_add_distrib (s:=F.I),sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at le
  exact le.trans (by omega)

theorem left_le (F : Tree) (G : Network) (s : Paint) : left F G s ≤ 2*G.E.card :=
  (sum_le_sum_of_subset sdiff_subset).trans_eq (Visit.total G)

theorem units_le (sm : Peel.Short n F.I) (ed : Peel.Short n G.E) : units n F G s q ≤ 14*2^n := by
  have := sm.card
  have := ed.card
  have := burden_le F s
  have := left_le F G s
  have := volume_limit n q
  have := card_le_card F.roots
  unfold units structural; omega

theorem Shrinks.exact (h : Shrinks F s H s') :
    burden H s' + (∑ i ∈ hidden F s \ hidden H s', ((F.C i).card + 1)) = burden F s := by
  have eq := sum_congr rfl (fun i hi => congrArg (fun v : Nodes => v.card+1) (h.same i hi))
  unfold burden
  rw [eq,add_comm,sum_sdiff h.sub]

theorem Shrinks.drop (h : Shrinks F s H s') (sub : T ⊆ hidden F s \ hidden H s') :
    burden H s' + T.card ≤ burden F s := by
  rw [←h.exact]
  apply Nat.add_le_add_left
  have := card_le_card sub
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one]
  omega

theorem new_sub (h : Spread F s H s' S) : S ⊆ hidden F s \ hidden H s' := by
  intro i hi
  obtain ⟨a,no⟩ := mem_sdiff.mp (h.new ▸ hi)
  obtain ⟨l,o⟩ := mem_lit.mp a
  have hl : i ∈ F.leaves := h.leaves ▸ l
  exact mem_sdiff.mpr ⟨mem_hidden.mpr ⟨F.leaves_sub hl,fun w => no (mem_lit.mpr ⟨hl,w⟩)⟩,
    fun q => (mem_hidden.mp q).2 o⟩

theorem left_eq (h : Spread F s H s' S) (leaves : H.leaves = G.V) :
    left H G s' + amount G S = left F G s := by
  have sub : lit H s' ⊆ G.V := leaves ▸ filter_subset ..
  have eq : (G.V \ lit F s) \ S = G.V \ lit H s' := by
    ext i; have := @h.old i; have := @sub i
    simp only [h.new,mem_sdiff]; tauto
  have sm : S ⊆ G.V \ lit F s := h.new.symm ▸ sdiff_subset_sdiff sub Subset.rfl
  unfold left amount; rw [←eq,sum_sdiff sm]

theorem Pays.spent (a : Pays F s H s' S k) (h : Spread F s H s' S) (leaves : H.leaves = G.V)
    (inc : volume n q' ≤ volume n q + amount G S) :
    3*units n H G s' q' + (k + S.card + amount G S + 1) ≤ 3*units n F G s q := by
  have := left_eq h leaves
  unfold Pays at a; unfold units; omega

end
end GM.Walk

