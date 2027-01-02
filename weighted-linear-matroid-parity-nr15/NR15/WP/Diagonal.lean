import NR15.WP.Window

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

abbrev Gather (F X : Type) := Span × X × Ref F
def sample (v : Sensor F X) (w : Gather F X) :=
  collect w.1.2 (fun j => readAt (v.value w.2.1) w.2.2 (w.1.2 j))

def packed (v : Sensor F X) (w : Gather F X) := sample v w w.1.1
def amount (v : Sensor F X) (w : Gather F X) := w.1.1*(v.width w.2.1+1)

theorem sample_spec (t : Window R V γ mn mx rows)
    (u : Only R γ a β) (w : ShowAt (pane R mn mx) (readAt (sens.value base) ref₀) a) :
    Data (packed sens (side rows β,base,ref₀)) (crop mn mx a) := by
  apply fill ((u.crop _ _).lists t.seen)
  intro i l
  have y := t.lists β i l
  obtain ⟨_,_,x,o⟩ := t.short y
  exact (w _ y).trans (crop_at x o).symm

theorem quick_packed (v : Sensor F X) : Quick F (amount v) (packed v) := by
  let D := (Gather F X × ℕ) × Vector F
  let g (t : D) := (t.1.1.2.1,t.1.1.2.2,t.1.1.1.2 t.1.2)
  let u (t : D × F) := add t.1.2 (t.1.1.1.1.2 t.1.1.2) t.2
  refine Quick.loop (s:=sample v) (d:=fun w => v.width w.2.1) (n:=fun w => w.1.1)
    (by circuit) (Quick.fixed _ ?_) (v.locate.use (show Fixed F g by unfold g;circuit)
      (show Fixed F u by unfold u; circuit)) (fun _ _ _ => rfl) (fun _ => le_rfl)
  simp only [sample,collect,empty]
  circuit

abbrev Difference (F X : Type) := (Span × X) × Ref F × Ref F × F

def many (v : Sensor F X) (w : Difference F X) (r : Ref F) :=
  vec (packed v (w.1.1,w.1.2,r))
def difference (v : Sensor F X) (w : Difference F X) :=
  blend (w.1.1,w.2.2.2,many v w w.2.1,many v w w.2.2.1)

theorem difference_spec (w : Window R V γ mn mx rows)
    (x : Only R γ a β) (y : Only R γ b β)
    (d : ShowAt (pane R mn mx) (readAt (sens.value base) ref₀) a)
    (e : ShowAt (pane R mn mx) (readAt (sens.value base) ref₁) b) :
    Data (difference sens ((side rows β,base),ref₀,ref₁,t))
      (crop mn mx (a - t • b)) := by
  unfold difference many
  dsimp only
  rw [(sample_spec w x d).cells,(sample_spec w y e).cells]
  have m : crop mn mx (a - t • b) = crop mn mx a - t • crop mn mx b := by
    funext i; simp only [crop,cap,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    split_ifs <;> simp
  rw [m]
  exact mix (x.crop ..) (y.crop ..) w.seen _

theorem quick_difference (v : Sensor F X) :
    Quick F (fun w : Difference F X => w.1.1.1 * (v.width w.1.2+1)) (difference v) := by
  have g := quick_packed v
  have a := g.compose (show Fixed F (fun w : Difference F X => (w.1.1,w.1.2,w.2.1)) by circuit)
  have b := g.compose (show Fixed F (fun w : Difference F X => (w.1.1,w.1.2,w.2.2.1)) by circuit)
  exact ((Quick.fixed _ Fixed.var).pair (a.pair b)).thenFixed
    (show Fixed F (fun x : Difference F X × Vector F × Vector F =>
      (x.1.1.1,x.1.2.2.2,vec x.2.1,vec x.2.2)) by circuit)
    |>.after quick_blend (fun x => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))

end NR15.WP
