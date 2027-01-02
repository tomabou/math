import NR15.Root.MdPaint
import NR53.WideLabLedgerClosing
import NR53.PagePath
import NR15.Run.Compile
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {z : Palette} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}


open Branched.Rescan.Period Packing

/-- Physical data available at the moment of freezing. Missing owners use
the first out-of-range natural number, including at formerly frozen sites. -/
abbrev Stamp := (ℕ × Mem Bool) × Mem ℤ × Mem ℕ
namespace Stamp

variable (u₀ : Stamp)

def mask := tab false u₀.1.1 fun i => decide (u₀.2.2 i = i)
def paint : Paint := (u₀.1,mask u₀,u₀.2.1,enumerate (mask u₀) u₀.1.1,preimages u₀.2.2 u₀.1.1)
def tables : Tables :=
  (fun _ => 0,u₀.2.2,fun _ => 0,fun _ => 0,u₀.2.1,fun _ => 0,mask u₀,mask u₀,
    paint u₀ |>.key,paint u₀ |>.key,paint u₀ |>.localAxes)
def filler (F : Type) [Field F] : Front.Pile F :=
  (0,0,fun _ => (0,0,0,((0,0),fun _ => 0,fun _ _ => 0,fun _ => 0),0,0,0))
def stash (F : Type) [Field F] (u : Tables) : ArchiveData F :=
  ((0,0),fun _ => filler F,(0,fun _ _ => vacantSlot,fun _ => junction F 0 (fun _ => (0,0))),u)

def start (u : Stamp) (b : Flip.Board F) : Desk F :=
  (((paint u).issue F,u.2.2,b),stash F (tables u))

structure Recorded (u : Stamp) (B : Base V n) (r : ℕ) : Prop where
  size : u.1.1 = n
  rows : ((range n).filter (fun i => u.1.2 i)).card ≤ r
  owner : ∀ g, ∀ i ∈ B.area g, u.2.2 i.val = (B.axis g).val
  cold : ∀ i : Fin n, (∀ g, i ∉ B.area g) → u.2.2 i.val = n
  price : ∀ g, ∀ i ∈ B.area g, u.2.1 i.val = B.price g i
  tone : B.side = signs (fun i => u.1.2 i.val)

variable {u : Stamp}
theorem Recorded.here (h : Recorded u B r) :
    u.2.2 i.val = (B.axis g).val ↔ i ∈ B.area g := by
  refine ⟨?_,h.owner g i⟩
  intro e
  by_cases t : ∃ j, i ∈ B.area j
  · obtain ⟨j,y⟩ := t
    rwa [← B.injective (Fin.ext ((h.owner j _ y).symm.trans e))]
  rw [h.cold _ (not_exists.mp t)] at e
  exact (B.axis g).isLt.ne' e |>.elim

theorem Recorded.masked (h : Recorded u B r) : mask u i.val = true ↔ ∃ g, B.axis g = i := by
  simp only [mask,tab_in _ _ (i.isLt.trans_eq h.size.symm),decide_eq_true_eq]
  constructor
  · intro a
    by_cases t : ∃ j, i ∈ B.area j
    · obtain ⟨j,y⟩ := t
      exact ⟨j,Fin.ext ((h.owner j _ y).symm.trans a)⟩
    rw [h.cold _ (not_exists.mp t)] at a
    exact (i.isLt.ne' a).elim
  rintro ⟨g,rfl⟩
  exact h.owner _ _ (B.mem g)

theorem Recorded.colored (h : Recorded u B r) : Colored (paint u) B r := by
  refine ⟨h.size,h.rows,fun i => h.masked,?_,?_,h.price,h.tone⟩
  · change Names (enumerate (mask u) u.1.1) _
    rw [h.size]
    exact enum_names B.injective (fun _ => h.masked)
  intro g
  change Listed (preimages u.2.2 u.1.1 (B.axis g).val) _
  rw [h.size]
  apply named_preimages
  · exact Fin.val_injective.comp Subtype.val_injective
  · intro i;exact i.val.isLt
  intro j v
  let i : Fin n := ⟨j,v⟩
  change u.2.2 i.val = (B.axis g).val ↔ _
  rw [h.here]
  refine ⟨fun e => ⟨⟨i,e⟩,rfl⟩,?_⟩
  rintro ⟨⟨k,p⟩,f⟩
  exact (show k = i from Fin.ext f) ▸ p

variable {b : Flip.Board F} {s₀ : Fin n → Bool}

theorem Recorded.archive (h : Recorded u B r)
    (y : Flip.Encodes b (physical A) s₀)
    (z : B.side = signs s₀) :
    Closing (start u b) (Function.Embedding.refl _) B (starter F B)
      (r + Fintype.card V) s₀ A := by
  have k := h.colored.stored F
  refine ⟨k,starter_valid F B,?_,?_,fun _ _ _ => ⟨_,rfl⟩,y,h.owner,?_⟩
  · intro g i p
    change u.2.2 i.val < n ∧ (identity u.1.1).2.1 (u.2.2 i.val) = (B.axis g).val
    rw [h.owner g i p,h.size]
    exact ⟨(B.axis g).isLt,tab_in _ _ (B.axis g).isLt⟩
  · intro g i _
    change signs s₀ i = edge (B.axis g) (B.axis g) B.side i
    by_cases t : i = B.axis g <;> simp [edge,z,switch,t]
  intro i
  change (decide (u.2.2 i.val < (start u b).width) && mask u (u.2.2 i.val)) = true ↔ _
  have a : (start u b).width = n := k.link.size
  rw [a]
  by_cases v : ∃ g, i ∈ B.area g
  · obtain ⟨g,p⟩ := v
    rw [h.owner g _ p,Bool.and_eq_true,decide_eq_true_eq,h.masked]
    exact iff_of_true ⟨(B.axis g).isLt,g,rfl⟩ ⟨g,p⟩
  rw [h.cold _ (not_exists.mp v)]
  simp [v]

theorem pay_paint (a : J → Stamp) (h : Budget T)
    (p : ∀ i, ((a i).1.1:ℝ) ≤ T i) : Paid F a (fun i => paint (a i)) T := by
  let w := Fixed.var (F:=F) (X:=Stamp)
  let t := Fixed.var (F:=F) (X:=Stamp × ℕ)
  let n := w.fst.fst
  have g := n.payTab (.bit false) ((t.fst.snd.snd.get t.snd).eq t.snd) a h p
  have l := n.preimages (t.fst.snd.snd.get t.snd) a h p
  let α := Fixed.var (F:=F) (X:=(Stamp × Mem Bool) × ℕ)
  have k := (Paid.input.pair g).seq (Fixed.left.fst.fst.enumerate (α.fst.snd.get α.snd) _ h p)
  exact Paid.input.fst.pair (g.pair (Paid.input.snd.fst.pair (k.pair l)))

theorem pay_start (a : J → Stamp × Flip.Board F) (h : Budget T)
    (p : ∀ i, ((a i).1.1.1:ℝ) ≤ T i) :
    Paid F a (fun i => start (a i).1 (a i).2) T := by
  have w : Paid F a (fun i => paint (a i).1) T := Paid.input.fst.seq (pay_paint _ h p)
  have b := w.seq (paid_paint _ h p)
  let k : (Stamp × Flip.Board F) × Paint → Tables := fun a =>
    (fun _ => 0,a.1.1.2.2,fun _ => 0,fun _ => 0,a.1.1.2.1,fun _ => 0,a.2.mask,a.2.mask,
      a.2.key,a.2.key,a.2.localAxes)
  have z : Fixed F (fun a => stash F (k a)) := by dsimp [k]; circuit
  exact (b.pair (Paid.input.fst.snd.snd.pair Paid.input.snd)).pair
    ((Paid.input.pair w).seq (z.paid _ h))

end Stamp
end Ledger
end NR53.Wedge.Spin.Deferred
