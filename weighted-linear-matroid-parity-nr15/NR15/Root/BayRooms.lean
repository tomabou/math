import NR15.Root.BaySplit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Bay
open NR53 NR15.Run NR15.Root.Hollow Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
variable {I F : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K B : Matrix I I F} {P V R : Finset ℕ} {A C : Columns F} {a b c d : Col F}
    {p : ℕ → I} {f v : ℕ → I → F} {D Y : ℕ → Finset I} {t : Bool → I}
    {S T U Q : Finset I} {i j k : ℕ} {l m : I} {α β : Bool}
    {x y z g : I → F}

variable (w : Plan K P V D p f t) (q : Chosen K P V D Y)


theorem singleton (m : On {l} x) : x = x l • axis F l := by
  ext k
  by_cases w : k = l
  · simp [w,axis]
  rw [m _ (by simpa using w)]
  simp [axis,w]

theorem against (m : On {l} x) (e : (K *ᵥ y) l = 0) : link K x y = 0 := by
  rw [singleton m,Hollow.link,smul_dotProduct,axis_dot,e,smul_zero]

include w q

theorem Plan.roof (i : Transit.Probes P V) (m : Unseen (inputs P V Y t i) (sense P V f i) x)
    (α : Bool) : (K *ᵥ x) (t α) = 0 := by
  cases i with
  | inl i =>
    exact w.bound _ (mem_inter.mp i.property).1 α x
      ⟨m.1.mono (q.sub _ (mem_inter.mp i.property).1),m.2⟩
  | inr β =>
    rw [singleton (l:=t β) m.1,mulVec_smul,Pi.smul_apply]
    change _ • (K (t α) ⬝ᵥ axis F (t β)) = _
    rw [dot_axis,w.pair,smul_zero]

theorem Plan.rooms :
    Rooms K (whole P Y t) (inputs P V Y t) (sense P V f) (stamp P Y f) := by
  refine ⟨w.input_sub q,w.apart q,fun j _ m => w.own q j m,?_,?_,?_⟩
  · rintro x _ m (j|α)
    · exact part (mem_inter.mp j.property).1 m
    exact zero_dotProduct _
  · intro x _ m l z a
    rcases mem_whole.mp z with ⟨j,h,g⟩|⟨α,rfl⟩
    · have b : j ∈ P \ V :=
        mem_sdiff.mpr ⟨h,fun r => a (.inl ⟨j,mem_inter.mpr ⟨h,r⟩⟩) g⟩
      rw [q.source _ b,w.source _ b,mem_singleton] at g
      rw [g,w.lone q b m]
    exact False.elim (a (.inr α) (mem_singleton_self _))
  rintro (i|α) j e x y h g
  · cases j with
    | inl j =>
      have a := (mem_inter.mp i.property).1
      have b := (mem_inter.mp j.property).1
      exact w.wall i.val a j.val b (fun r => e (congrArg Sum.inl (Subtype.ext r)))
        x y ⟨h.1.mono (q.sub _ a),h.2⟩ ⟨g.1.mono (q.sub _ b),g.2⟩
    | inr β =>
      rw [Hollow.link,w.alt.skew,← Hollow.link,against g.1 (w.roof q (.inl i) h β),neg_zero]
  exact against h.1 (w.roof q j g α)

end NR15.Root.Bay
