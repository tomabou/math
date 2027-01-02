import NR15.Root.Ratio

/-! The dense and sparse trials share one closure rule. A successful
comparison has two directions of correctness. Every discrepancy it
emits is forced in all target cuts, while its remaining entries are
proportional. It need not recover a particular target cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR15.Root.Path Matrix Finset
variable {F I H : Type} [Field F] [Fintype I] [DecidableEq I] [DecidableEq F]
  {K : Matrix I I F} {w : I → ℕ} {a : ℕ} {i j : I} {S T : Finset I}
  {L : I → H}

structure Trial (K : Matrix I I F) (L : I → H) where
  target : Finset I → Prop
  mark : I → Prop
  allow : I → Prop
  proper : ∀ {S}, target S → Proper L K S
  permits : ∀ {S i}, target S → i ∈ S → allow i
  exposed : ∀ {S i}, target S → i ∈ S → (mark i ↔ Exposed K S i)

def denseTrial (K : Matrix I I F) (L : I → H) (w : I → ℕ) (a : ℕ) : Trial K L where
  target S := Proper L K S ∧ Dense K w a S
  mark i := 2*a < deg K w i
  allow i := True
  proper h := h.1
  permits _ _ := trivial
  exposed h m := ⟨fun v => heavy h.2.1 (by omega),h.2.exposed m⟩

namespace Trial

variable {t : Trial K L}

def Compare (t : Trial K L) (i j : I) (ok : Bool) (D : Finset I) :=
  (∀ S, t.target S → i ∈ S → j ∈ S → ok = true ∧ D ⊆ S) ∧
  (ok = true → ∃ c : F, ∀ x ∉ D, K x j = c * K x i)

theorem reject (h : ∀ S, t.target S → i ∈ S → j ∈ S → False) :
    t.Compare i j false ∅ :=
  ⟨fun _ a b c => (h _ a b c).elim, by simp⟩

theorem conflict {χ : I → Bool} (f : ∀ i j, χ i = χ j → K i j = 0)
    (m : t.mark i) (n : t.mark j) (u : χ i ≠ χ j) :
    t.Compare i j false ∅ := by
  apply reject
  intro S a b c
  have e := (t.exposed a b).mp m
  have h := same_hits (t.proper a).2.2.2 b c e ((t.exposed a c).mp n)
  obtain ⟨x,p,q⟩ := e
  have r := mem_hits.mp (mem_sdiff.mp
    (h ▸ mem_sdiff.mpr ⟨mem_hits.mpr q,p⟩ : x ∈ hits K j \ S)).1
  have m₁ : χ x ≠ χ i := fun g => q (f _ _ g)
  have m₂ : χ x ≠ χ j := fun g => r (f _ _ g)
  cases h₁ : χ i <;> cases h₂ : χ j <;> cases h₃ : χ x <;> simp_all

theorem shut (h : t.target S) (m : i ∈ S) (q : ¬t.mark i) : hits K i ⊆ S := by
  intro x j
  by_contra e
  exact q ((t.exposed h m).mpr ⟨_,e,mem_hits.mp j⟩)

end Trial

def diff (K : Matrix I I F) (i j : I) (q : F) :=
  univ.filter (fun x => K x j ≠ q * K x i)

@[simp] theorem mem_diff {x : I} {q : F} : x ∈ diff K i j q ↔ K x j ≠ q * K x i :=
  by simp [diff]

theorem diff_search {q : F} {t : Trial K L}
    (r : ∀ S, t.target S → i ∈ S → j ∈ S → ∀ x ∉ S, K x j = q * K x i) :
    t.Compare i j true (diff K i j q) := by
  refine ⟨fun S h b c => ⟨rfl,?_⟩,fun _ => ⟨q,?_⟩⟩
  · intro x d
    by_contra n
    exact mem_diff.mp d (r S h b c x n)
  exact fun x d => by simpa using d

theorem diff_large {q : F} {t : Trial K L}
    (r : ∀ S, t.target S → i ∈ S → j ∈ S → ∀ x ∉ S, K x j = q * K x i)
    (s : ∀ S, t.target S → mass w S ≤ a)
    (d : T ⊆ diff K i j q) (e : a < mass w T) :
    t.Compare i j false ∅ := by
  apply Trial.reject
  intro S h b c
  have v := ((diff_search r).1 S h b c).2
  exact (not_lt.mpr ((mono (d.trans v)).trans (s S h))) e

theorem dense_good {l : List I}
    (d : l.Nodup) (b : 2*a < mass w l.toFinset) (h : l.toFinset ⊆ hits K i)
    (m : 2*a < deg K w j) :
    let q := (tally w (fun x => K x j / K x i) l).1
    ∀ S, (denseTrial K L w a).target S → i ∈ S → j ∈ S → ∀ x ∉ S, K x j = q * K x i :=
  fun _ g c e => (consensus_ratio d g.2.1 b h g.1.2.2.2 c e (heavy g.2.1 (by omega))).2

end NR15.Root.DNS
