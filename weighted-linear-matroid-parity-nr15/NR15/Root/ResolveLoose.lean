import NR15.Root.TrimParts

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

def measured (v : Seed F) (l : Stack) (y : Wins) :=
  Stack.spread l (fun _ => 0) fun i =>
    let j := up v i
    let r := (y.2 j).2
    matrix v i r / matrix v j r
def tag (y : Wins) (keys : Mem Stack) (D : Mem F) (i : ℕ) : Label F :=
  (keys i,(y.2 i).1,i,D)
def actual (h : I → I) (e : I → ℕ) (y : Wins) (D : Mem F) (i : I) : Section I F :=
  if (y.2 (e i)).1 then .first (kids h i) i (D ∘ e) else .second (kids h i) i

include groups in
theorem actual_tag : Spells e (actual h e y D i) (tag y keys D (e i)) := by
  unfold actual
  split
  next a => exact ⟨groups _,a,rfl,fun _ _ => rfl⟩
  next a => exact ⟨groups _,Bool.eq_false_iff.mpr a,rfl⟩

theorem kids_unit (a : h i = i) : UnitStar h i (kids h i) :=
  ⟨a,fun _ => by simp [kids]⟩

include s l₀ t₀ q₀ closed sub ok g a
theorem resolve_loose (grades : Graded K p Neg.neg) (r : i ∈ heads₀)
    (u : kids h i ⊆ U) (w : U ⊆ T) (n : ℕ) :
    let c := actual h e hits (measured v l hits) i
    OrderedParts K h n U [c] (U \ kids h i) ∧ Tint χ p c ∧ Strict K [c] := by
  obtain ⟨r,d⟩ := mem_filter.mp r
  have k := kids_unit d
  have b : kids h i ⊆ S := fun j y => closed _ r _ (((k.2 _).mp y).trans d.symm)
  have x := ok _ r
  unfold FreeAt at x
  rw [d] at x
  dsimp only [actual]
  split
  next m =>
    obtain ⟨j,y,z,ne⟩ := pointed_line s l₀ t₀ q₀ m
    have w' := x.resolve_left (fun t => ne (t _ y))
    let c := measured v l hits ∘ e
    have val (k' : I) (y' : k' ∈ kids h i) : c k' = K j k' / K j i := by
      have m' : e k' ∈ support l := l₀.1.symm ▸ mem_image_of_mem _ (b y')
      simp only [c,Function.comp_apply,measured,Stack.spread_on m',s.index,
        (k.2 _).mp y',z,s.input]
    refine ⟨first_section k u a ((val i k.mem).trans (div_self ne)) ?_,?_,?_⟩
    · intro j' d' z' u'
      obtain ⟨_,_,q',p'⟩ := w' _ (sub (b d')) ((k.2 _).mp d')
      change K z' j' = c j' * K z' i
      rw [val _ d',p' _ y,p' _ (w u'),mul_div_cancel_right₀ _ ne]
    · intro j' q' n'
      change c j' ≠ 0 at n'
      rw [val _ q'] at n'
      have no : K j j' ≠ 0 := fun e => n' (by rw [e,zero_div])
      exact ⟨(g _ _ no).trans (g _ _ ne).symm,(grades _ _ no).trans (grades _ _ ne).symm⟩
    exact fun _ _ _ _ => ⟨j,i,ne⟩
  next m =>
    refine ⟨second_section k u ?_,trivial,?_⟩
    · intro j z
      by_contra ne
      have b := w z
      obtain ⟨d,_,_⟩ := x.resolve_left (fun t => ne (t _ b)) i (sub r) d
      have c : χ j = true := by have w := g j i ne; cases z : χ j <;> simp_all only [Bool.not_false,Bool.not_true,Bool.true_eq_false]
      exact m (fires s l₀ t₀ q₀ r (mem_filter.mpr ⟨mem_univ _,c⟩) b ne).2
    intro S i f h
    simp at h

end NR15.Root.Partition
