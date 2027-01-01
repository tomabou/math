import FastLDMI.Execution.Header
import FastLDMI.Blocking.Pipe.Tree.Install

/-! # Installing the supplied ordered lists without any reconstruction

A site arrives with its list. The installer consumes each list for the
membership table and retains its pointer. The cost has the subcall to
`enter` on that very list. The simulation preserves the exact final
matrix, cursor, groups and time. -/

namespace FastLDMI.Blocking.Tree.Front
open Route Route.Pipe Route.Pipe.Memo Route.Pipe.Memo.Conveyor Route.Pipe.Memo.Conveyor.Scalar
open LDMI Arms Arms.Dag Finset Control Numeric Numeric.Power
open MM (Result)
open MM.Schur (Sq)
noncomputable section

variable {K : Type} {N k b t m quota acc : ℕ} {X : Group N K}
  {ll rr : List (Group N K)} {axis : Axis (Fin N)} {g : Fin N → Fin N}
  {B : Sq K N} {S P : Finset (Fin N)} {u v i j : Fin N}
  {s : Stack N K} {f : Forecast N K}

variable [Field K] [DecidableEq K] {c : ℕ} {z z' : Physical N K}
  {as₀ : List (SiteRef N K)} {xs : List (Header N K)}

def installFee (build install : ℕ) :=
  readNode 2+callWith 7+build+callWith 5+install+
    fields 2+fields 3+arith1+arith1+callWith 7+formNode 2+produce 3

inductive Put (axis : Axis (Fin N)) (g : Fin N → Fin N) (B : Sq K N) (k : ℕ) :
    List (SiteRef N K) → ℕ → Physical N K → List (Header N K) → ℕ → Physical N K → ℕ → Prop
  | nil {b z} : Put axis g B k [] b z [] b z nullWork
  | cons {a b t x z₀ z₁ as₀ xs c z₂ m f} {e : TF.Engine (Fin N) K} :
      BuildOne axis g B k a.site e t →
      enter a b e z₀ = ⟨(x,z₁),f⟩ →
      Put axis g B k as₀ x.view.bound z₁ xs c z₂ m →
      Put axis g B k (a::as₀) b z₀ (x::xs) c z₂ (installFee t f+m)

theorem installed (a : SiteRef N K) (ha : a.Valid axis) (b t : ℕ) (e : TF.Engine (Fin N) K)
    (z : Physical N K) :
    let x := enter a b e z
    x.value.1.view = ⟨a.site,e,b⟩ ∧
    stepWork axis x.value.1.view z t = installFee t x.cost := by
  have h := (enter_exact a ha b e z).2.2
  have v := equip_eq axis a.site b e z
  rw [h] at v
  have r := (Prod.mk.inj v).1
  dsimp only
  refine ⟨r,?_⟩
  rw [r]
  simp only [stepWork,h,installFee]

theorem put_to (p : Put axis g B k as₀ b z xs c z' t)
    (h : ∀ a ∈ as₀, SiteRef.Valid a axis) :
    (∀ x ∈ xs, Header.Valid x axis) ∧
    Install axis g B k (as₀.map SiteRef.site) b z (xs.map Header.view) c z' t := by
  induction p with
  | nil => exact ⟨by simp,.nil⟩
  | @cons a b t x z₀ z₁ as₀ xs c z₂ m f e start run _ ih =>
    obtain ⟨proper,h₁⟩ := ih fun j u => h j (.tail _ u)
    have ok := h a (.head _)
    have y := enter_exact a ok b e z₀
    have u := installed a ok b t e z₀
    rw [run] at y u
    constructor
    · exact List.forall_mem_cons.mpr ⟨y.1,proper⟩
    · have he : stepWork axis x.view z₀ t = installFee t f := u.2
      rw [← he,List.map_cons,List.map_cons]
      exact .cons start (congrArg Result.value y.2.2) h₁

theorem put_from {D : List (Zone N K)}
    (p : Install axis g B k D b z ll c z' t) (eq : as₀.map SiteRef.site = D)
    (h : ∀ a ∈ as₀, SiteRef.Valid a axis) :
    ∃ xs, Put axis g B k as₀ b z xs c z' t ∧ xs.map Header.view = ll := by
  induction p generalizing as₀ with
  | nil =>
    obtain rfl := List.map_eq_nil_iff.mp eq
    exact ⟨[],.nil,rfl⟩
  | @cons W b t X z₀ z₁ D ll c z₂ m e start run _ ih =>
    cases as₀ with
    | nil => simp at eq
    | cons a as₀ =>
      obtain ⟨rfl,heq⟩ := List.cons.inj eq
      have ha := h a (.head _)
      have ht := (enter_exact a ha b e z₀).2.2
      rw [ht] at run
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj run
      obtain ⟨xs,f,rfl⟩ := ih heq fun j u => h j (.tail _ u)
      rw [(installed a ha b t e z₀).2]
      exact ⟨(enter a b e z₀).value.1::xs,.cons start rfl f,rfl⟩

theorem install_exact (h : ∀ a ∈ as₀, SiteRef.Valid a axis) :
    Install axis g B k (as₀.map SiteRef.site) b z ll c z' t ↔
      ∃ xs, Put axis g B k as₀ b z xs c z' t ∧ xs.map Header.view = ll ∧
        ∀ x ∈ xs, Header.Valid x axis := by
  constructor
  · intro p
    obtain ⟨xs,r,eq⟩ := put_from p rfl h
    exact ⟨xs,r,eq,(put_to r h).1⟩
  · rintro ⟨xs,r,rfl,_⟩
    exact (put_to r h).2

end
end FastLDMI.Blocking.Tree.Front
