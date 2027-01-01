import GeneralMatching.Directed.Level
import GeneralMatching.Isolation

/-!
補題 8 の有限被覆。比較に使う関数の個数を数えるだけで、
比較結果の表や候補集合をアルゴリズムは生成しない。
-/
namespace GM.Param
open Finset
open Directed (Weight)
noncomputable section

variable {T O ι : Type} {S U : Set T} {P Q : Set T → Prop} {k l : ℕ}

def Cover (S : Set T) (k : ℕ) (P : Set T → Prop) :=
  ∃ F : Finset (Set T), F.card ≤ k ∧ (∀ U ∈ F, U ⊆ S ∧ U.Nonempty ∧ P U) ∧
    ∀ u ∈ S, ∃ U ∈ F, u ∈ U

def Fixed (U : Set T) (f : T → O) := ∀ u ∈ U, ∀ v ∈ U, f u = f v

theorem Cover.classify (g : T → ℕ) (size : ∀ u ∈ S, g u < k)
    (ok : ∀ U ⊆ S, U.Nonempty → Fixed U g → P U) : Cover S k P := by
  classical
  let cell (n : ℕ) : Set T := {u ∈ S | g u = n}
  let F := ((range k).image cell).filter Set.Nonempty
  refine ⟨F,(card_filter_le ..).trans (card_image_le.trans (card_range _).le),?_,?_⟩
  · intro U hu
    obtain ⟨ha,ne⟩ := mem_filter.mp hu
    obtain ⟨n,_,rfl⟩ := mem_image.mp ha
    have sub : cell n ⊆ S := fun _ h => h.1
    exact ⟨sub,ne,ok _ sub ne (fun _ hx _ hy => hx.2.trans hy.2.symm)⟩
  · intro u hu
    have hc : u ∈ cell (g u) := ⟨hu,rfl⟩
    exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem cell (mem_range.mpr (size _ hu)),u,hc⟩,hc⟩

theorem Cover.weaken (h : Cover S k P) (b : k ≤ l) : Cover S l P := by
  obtain ⟨f,size,hf,c⟩ := h
  exact ⟨f,size.trans b,hf,c⟩

theorem Cover.implies (h : Cover S k P) (imp : ∀ U ⊆ S, U.Nonempty → P U → Q U) :
    Cover S k Q := by
  obtain ⟨f,size,hf,c⟩ := h
  refine ⟨f,size,fun U hu => ?_,c⟩
  obtain ⟨sub,ne,p⟩ := hf _ hu
  exact ⟨sub,ne,imp _ sub ne p⟩

theorem Cover.refine (h : Cover S k P) (step : ∀ U ⊆ S, U.Nonempty → P U → Cover U l Q) :
    Cover S (k*l) Q := by
  classical
  obtain ⟨F,size,hf,c⟩ := h
  have go (U : Set T) (hu : U ∈ F) : Cover U l Q := by
    obtain ⟨sub,ne,p⟩ := hf _ hu
    exact step _ sub ne p
  unfold Cover at go
  choose! f fe using go
  refine ⟨F.biUnion f,(card_biUnion_le_card_mul _ _ l (fun i hi =>
    (fe i hi).1)).trans (Nat.mul_le_mul_right _ size),?_,?_⟩
  · intro V hv
    obtain ⟨U,hu,hv⟩ := mem_biUnion.mp hv
    obtain ⟨sub,p⟩ := (fe U hu).2.1 _ hv
    exact ⟨sub.trans (hf _ hu).1,p⟩
  · intro u hu
    obtain ⟨U,hU,hm⟩ := c _ hu
    obtain ⟨V,hV,hv⟩ := (fe U hU).2.2 _ hm
    exact ⟨V,mem_biUnion.mpr ⟨U,hU,hV⟩,hv⟩

theorem Cover.outputs {f : T → O} (h : Cover S k (fun U => Fixed U f)) :
    ∃ s : Finset O, s.card ≤ k ∧ ∀ u ∈ S, f u ∈ s := by
  classical
  obtain ⟨F,size,hf,c⟩ := h
  let p (U : F) := (hf _ U.property).2.1.choose
  refine ⟨F.attach.image (fun U => f (p U)),card_image_le.trans (by simpa using size),?_⟩
  intro u hu
  obtain ⟨U,hU,mem⟩ := c _ hu
  exact mem_image.mpr ⟨⟨U,hU⟩,mem_attach ..,(hf U hU).2.2 _
    (hf U hU).2.1.choose_spec u mem⟩

def rise (b t : ℝ) : Weight := (0,b*t)

/-- Fixed first component and affine second component. -/
def LinearOn (s : T → ℝ) (U : Set T) (f : T → Weight) :=
  ∃ c : Weight, ∃ b : ℝ, ∀ u ∈ U, f u = c + rise b (s u)

variable {s : T → ℝ} {f g : T → Weight}

namespace LinearOn

theorem const (s : T → ℝ) (S : Set T) (c : Weight) : LinearOn s S (fun _ => c) := by
  refine ⟨c,0,fun _ _ => ?_⟩
  simp [rise]

theorem mono (h : LinearOn s S f) (sub : U ⊆ S) : LinearOn s U f := by
  obtain ⟨a,b,eq⟩ := h
  exact ⟨a,b,fun _ hi => eq _ (sub hi)⟩

theorem congr (h : LinearOn s S f) (eq : ∀ i ∈ S, g i = f i) : LinearOn s S g := by
  obtain ⟨a,b,e⟩ := h
  exact ⟨a,b,fun i hi => (eq i hi).trans (e _ hi)⟩

theorem add (h : LinearOn s S f) (k : LinearOn s S g) :
    LinearOn s S (fun u => f u+g u) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a+c,b+d,fun u hu => ?_⟩
  simp only [h _ hu,k _ hu]
  ext <;> simp [rise]
  ring

theorem sub (h : LinearOn s S f) (k : LinearOn s S g) :
    LinearOn s S (fun u => f u-g u) := by
  obtain ⟨a,b,h⟩ := h
  obtain ⟨c,d,k⟩ := k
  refine ⟨a-c,b-d,fun u hu => ?_⟩
  simp only [h _ hu,k _ hu]
  ext <;> simp [rise]
  ring

theorem sum {I : Finset ι} {f : ι → T → Weight} (h : ∀ i ∈ I, LinearOn s S (f i)) :
    LinearOn s S (fun u => ∑ i ∈ I, f i u) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const ..
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self ..)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem scale (h : LinearOn s S f) (a : ℝ) :
    LinearOn s S (fun u => (a*(f u).1,a*(f u).2)) := by
  obtain ⟨c,b,h⟩ := h
  refine ⟨(a*c.1,a*c.2),a*b,fun u hu => ?_⟩
  simp only [h _ hu]
  ext <;> simp [rise]
  ring

end LinearOn

end
end GM.Param
