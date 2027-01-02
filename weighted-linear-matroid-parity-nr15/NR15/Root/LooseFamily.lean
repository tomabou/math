import NR15.Root.ResolveLoose

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Partition
open NR53 NR15.Run Finset NR15.Root.Flag NR15.Root.Flag.M1
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module

variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {K : Matrix I I F} {h : I → I} {e : I → ℕ} {χ : I → Bool} {p : I → ℤ}
    {S T U V B : Finset I} {v : Seed F} {f : I → F} {l t u : Stack} {L M : List (Section I F)}
    {i j k : I} {m n : ℕ} {A C : Inventory F} {q : Mem Bool} {D : Mem F}

variable (s : Stored K h e χ v)
    (l₀ : Stack.Lists l (S.image e)) (t₀ : Stack.Lists t ((dark χ univ).image e))
    (q₀ : pending e T q) (g : Graded K χ Bool.not) (pr : Graded K p Neg.neg)

variable {y : Wins} {keys : Mem Stack}
  (a : Stars K h) (closed : AllOrNone h S) (sub : S ⊆ T)
  (ok : ∀ i ∈ S, FreeAt K h χ T i)
  (groups : ∀ i, Stack.Lists (keys (e i)) ((kids h i).image e))

local notation "hits" => detect (tryRows v q l t)
local notation "heads₀" => S.filter fun j => h j = j

variable {z : List I}
def pendingKids (h : I → I) (z : List I) := univ.filter fun k => h k ∈ z

include s l₀ t₀ q₀ g pr a closed sub ok
theorem loose_family (nz : z.Nodup) (all : ∀ i ∈ z, i ∈ heads₀)
    (u : ∀ i ∈ z, kids h i ⊆ U) (w : U ⊆ T) (n : ℕ) :
    let M := z.map (actual h e hits (measured v l hits))
    OrderedParts K h n U M (U \ pendingKids h z) ∧ Toned χ p M ∧ Strict K M := by
  induction z generalizing U with
  | nil =>
    simp only [pendingKids,List.not_mem_nil,filter_false,sdiff_empty,List.map_nil]
    exact ⟨.nil _,by simp [Toned],by simp [Strict]⟩
  | cons i z ih =>
    obtain ⟨d,j⟩ := List.nodup_cons.mp nz
    obtain ⟨o,b,y⟩ := resolve_loose s l₀ t₀ q₀ g a closed sub ok pr
      (all i List.mem_cons_self) (u i List.mem_cons_self) w n
    have t₁ : ∀ k ∈ z, kids h k ⊆ U \ kids h i := by
      intro k m j' t
      refine mem_sdiff.mpr ⟨u k (.tail _ m) t,fun r => d ?_⟩
      rw [← (mem_filter.mp r).2,(mem_filter.mp t).2]
      exact m
    obtain ⟨o',b',y'⟩ := ih j (fun _ r => all _ (.tail _ r)) t₁ (sdiff_subset.trans w)
    have q₁ : (U \ kids h i) \ pendingKids h z = U \ pendingKids h (i::z) := by
      ext k
      simp [kids,pendingKids,and_assoc]
    rw [q₁] at o'
    exact ⟨o.append o',Toned.append (L:=[actual h e hits (measured v l hits) i]) (by simpa [Toned] using b) b',y.append y'⟩

omit t₀ q₀ g pr a closed sub ok in
theorem head_stack :
    ∃ u : List I, Seat.Refers e (extract l (fun j => decide (up v j = j))) u ∧
      u.Nodup ∧ ∀ i, i ∈ u ↔ i ∈ heads₀ := by
  let d := fun j => decide (up v j = j)
  have t : Stack.Lists (extract l d) ((heads₀).image e) := by
    convert Chain.take_lists l₀ d using 1 <;> try rfl
    ext j
    simp only [mem_filter,mem_image,d,decide_eq_true_eq]
    constructor
    · rintro ⟨k,⟨m,n⟩,rfl⟩
      exact ⟨⟨k,m,rfl⟩,by rw [s.index,n]⟩
    rintro ⟨⟨k,m,rfl⟩,n⟩
    exact ⟨k,⟨m,s.inj ((s.index _).symm.trans n)⟩,rfl⟩
  obtain ⟨u,r,z⟩ := Seat.denote t s.inj
  refine ⟨u,r,?_,z⟩
  rw [List.nodup_iff_pairwise_ne,List.pairwise_iff_getElem]
  intro i j x y m n
  exact m.ne (t.inj (mem_range.mpr (x.trans_eq r.1.symm))
    (mem_range.mpr (y.trans_eq r.1.symm)) ((r.2 i x).trans ((congrArg e n).trans (r.2 j y).symm)))

end NR15.Root.Partition
