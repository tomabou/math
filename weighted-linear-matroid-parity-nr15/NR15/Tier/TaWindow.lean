import NR15.Tier.TaMatch
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Petal
open NR15.Solo
open NR53 Matrix Finset Classical Skew Skew.Hubs
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I] [Fintype U]
  {D : Family F I U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x v : I → F} {i j k l h : I} {r : H} {a b : F} {color : I → Bool}

variable {d : Bool} {f : I → F}

variable {B K : Matrix I I F} {c w : I → F} {p : I → ℤ} {α : ℤ}
  {σ : Option (I × I)}
variable {d₀ : ℕ} {fire : Prop}
variable {G M : Matrix I I F} {z y : I → F}
variable {A : ArrayIn F} {s : State F} {r₁ : Arc F} {m : Mode F} {n : ℕ}

inductive Role (g : Guide E) (i j : I) : Mode F → Prop
  | cold (d : E.dark (R.ofAxis i)) : Role g i j (0,0)
  | sink (d : ¬E.dark (R.ofAxis i)) (b : ¬ E.full (R.ofAxis i)) : Role g i j (1,0)
  | heat (d : E.full (R.ofAxis i)) : Role g i j (2,g.coeff j)

structure SoloPair (g : Guide E) (color : I → Bool) (h i j : I) (m : Mode F)
    : Prop where
  part : Outer R color h i j
  held : Core g color h
  head : g.point h = h
  keep : g.point i ≠ h
  role : Role g i j m

theorem Merge.predict (u : Merge R σ color p α B c h i j A s)
    (q : Handle R color h σ) (v : Scene R B c p α)
    (d : Held g color h (flash σ B c p h)) (y : Outer R color h i j) :
    (g.point i = h ↔ ¬Room A s) ∧
      (g.point i ≠ h → ∃ m, Pick A s m ∧ SoloPair g color h i j m) := by
  refine ⟨by rw [u.room q v,← d.joins y,not_not],?_⟩
  intro e
  by_cases b : E.full (R.ofAxis i)
  · refine ⟨_,.grow (g.coeff j) ?_ ?_,⟨y,d.toCore,d.pin,e,.heat b⟩⟩
    · exact not_not.mp (mt (weak_fst.mpr) <| fun w => (d.full y).mp b ((u.weak q v).mp w))
    rw [u.weak q v,d.quiet y.fst y.snd]
    exact y.solo_hush d.visible d.prefer (d.solo i (by rw [d.pin];exact e)) b
  have c₁ : ¬Hit A (time s) (left s) := by
    rw [← weak_fst,u.weak q v,← not_not (a:=Quiet R color h _ i j 1 0),← d.full y]
    exact b
  have c₂ : ¬Hit A (time s) (right s) ↔ E.dark (R.ofAxis i) := by
    rw [← weak_snd,u.weak q v,d.frozen y,and_iff_right ((u.weak q v).mp (weak_fst.mpr c₁))]
  by_cases z : E.dark (R.ofAxis i)
  · exact ⟨_,.sleep c₁ (c₂.mpr z),⟨y,d.toCore,d.pin,e,.cold z⟩⟩
  exact ⟨_,.fall c₁ (not_not.mp (mt c₂.mp z)),⟨y,d.toCore,d.pin,e,.sink z b⟩⟩

theorem SoloPair.size (u : SoloPair g color h i j m) : m.1 < 3 := by
  cases u.role <;> simp

theorem SoloPair.one (u : SoloPair g color h i j m) :
    g.velocity i = 1 - first m ∧ g.vec i = axis F i := by
  obtain ⟨t,a,b,e,p⟩ := u
  cases p with
  | cold d =>
    rw [(g.waits _).mpr d,g.trivial_vec (E.inactive d)]
    simp [first]
  | sink d f =>
    obtain ⟨l,_,v,_⟩ := t.falls g f d
    rw [(g.falls _).mpr l,v];simp [first]
  | heat f =>
    obtain ⟨_,l,v,_⟩ := t.grows a (by rw [b];exact e) f
    rw [l,v];simp [first]

theorem SoloPair.two (u : SoloPair g color h i j m) :
    g.velocity j = 1 - last m ∧ g.vec j = axis F j - m.2 • axis F i := by
  obtain ⟨t,a,b,e,p⟩ := u
  cases p with
  | cold d =>
    have l : E.dark (R.ofAxis j) := by rw [t.right];exact d
    rw [(g.waits _).mpr l,g.trivial_vec (E.inactive l)]
    simp [last]
  | sink d f =>
    obtain ⟨_,l,_,v⟩ := t.falls g f d
    rw [l,v];simp [last]
  | heat f =>
    obtain ⟨l,_,_,v⟩ := t.grows a (by rw [b];exact e) f
    rw [(g.falls _).mpr l,v];simp [last]

end NR15.Petal
