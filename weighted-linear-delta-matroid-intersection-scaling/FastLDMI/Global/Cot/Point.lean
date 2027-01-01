import FastLDMI.Global.Cot.Fall

/-! # Point leaves need no changes to the physical table -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Cot
open Polar Bundle Arms Arbor Finder Badge Pulse Small Isle Spoke Clay Depot Slate Manual Seek Vault
noncomputable section

variable {V U W K : Type} [Fintype V] [DecidableEq V] [Field K] [DecidableEq K]
    [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]
    {P Q : Input V K} {T T' : Store V K} {B L M : Matrix V V K} {q r : V → ℤ} {x y : Bed V K}
    {C D E : Finset V} {N H R γ β : ℕ} {h i j g : V} {e : U → V}
    {φ ψ : V → K} {l : ℤ} {ω : Axis W} {v : Axis V} {m : V → V}
    {X Y : Info V K} {a : V → Twig V K} {t t' : Twig V K} {u n k : ℕ}
    {d : Depot.Grid V W} {p : Plan V W K}

    {S : Script V W K} {z : V → Script V W K} {j₀ : V} {A B₁ : Node V K} {a' : V → Twig V K}
    {s : List V} {b : Entry V W K}

    {Y' : Matrix V V K} {w : Book V K} {c : Entry V W K}

    {keep : Mask V} {l' : ℤ} {F F' J J' : Matrix V V K}

open Delivery
variable {R₀ R₁ : Register V W K} {F₀ F₁ : Matrix W V K} {r₀ : W}
    {cell : Spoke.Cell V K} {gift : Gift V W K} {Z : Info V K} {buckets : Finset ℕ}
    {G : Depot.Grid V W} {pool : List W}

variable {c₀ : Settings V W}

variable {i₁ i₂ : W}

variable {phase : Bool} {s₀ : Duo K} {A₀ A₁ : Matrix W W K}


theorem point_base (z : OrdinaryPoint P (inside C) h L)
    (r : Full c₀ R₀ F₀ ⟨C,h,q,.point⟩) : Basic c₀.d C F₀ := by
  obtain ⟨X,y,v⟩ := r
  cases y with
  | point p =>
    refine ⟨p.bare,?_⟩
    have b : h ∈ C := (z.singleton h).mpr rfl
    have s : Span (inside C) (fun _ : Unit => h) :=
      ⟨fun _ _ _ => rfl,fun _ => b,fun i u => ⟨(),((z.singleton i).mp u).symm⟩⟩
    have w := congrFun (congrFun (p.seed.factor s) ()) ()
    have x : X.physical h h = 1 := by simpa [mul_apply] using w
    intro i g
    rw [(z.singleton i).mp g,v _ b]
    funext j
    by_cases m : j = h
    · rw [m,x,Matrix.one_apply_eq]
    rw [(p.seed.off _ b _ (mt (z.singleton _).mp m)).2.1,Matrix.one_apply_ne (Ne.symm m)]

def addCell (v : Axis V) (R₀ : Register V W K) (h : V) (n : ℕ) (q : V → ℤ) :=
  Slate.change R₀ h n (some ⟨(Spoke.newborn K v q h).val,none⟩)

theorem point_start (z : OrdinaryPoint P (inside C) h L)
    (r : Basic c₀.d C F₀) :
    In c₀ R₀ F₀ ⟨C,h,q,.point⟩ (addCell c₀.v R₀ h C.card q) F₀ := by
  have g : h ∈ C := (z.singleton _).mpr rfl
  have e := single_seed K C h q
  have m := (Spoke.newborn_ok c₀.v e g (fun _ _ u _ n _ => (n ((z.singleton _).mp u)).elim)
    c₀.γ 0).1
  exact ⟨⟨_,.point ⟨e,⟨_,Slate.same ..,m⟩,r.1⟩,r.2⟩,
    outward g (fun _ _ => rfl)⟩

theorem point_stop (z : OrdinaryPoint P (inside C) h L)
    (r : Full c₀ R₀ F₀ ⟨C,h,q,.point⟩) :
    Out c₀ R₀ F₀ ⟨C,h,q,.point⟩ R₀ F₀ :=
  ⟨point_base z r,.unchanged ..⟩

end
end FastLDMI.Global.Cot
