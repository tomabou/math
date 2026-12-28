import GMP.Screen.Run

/-! # Four endpoints and a conditional pair of links -/

namespace GMP.Screen

open GMP.Execution GMP.Reduction.ArrayCode GMP.Cost

abbrev ed : ScalarTrace.Format K false Edge := .pair .index .index
abbrev two : ScalarTrace.Format K false Pair := .pair ed ed

def edge : T (Array ℕ × ℕ) Edge :=
  .bind (.read .index (.fst .arg) (.snd .arg) (number 0)) <|
  .bind (.idx .add (.snd (.fst .arg)) (number 1)) <|
  .bind (.read .index (.fst (.fst (.fst .arg))) (.snd .arg) (number 0)) <|
  .value ed (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

def labels : T (Array ℕ × ℕ) Pair :=
  .bind (.idx .mul (number 4) (.snd .arg)) <|
  .bind (.input (.pair (.fst (.fst .arg)) (.snd .arg)) edge) <|
  .bind (.idx .add (.snd (.fst .arg)) (number 2)) <|
  .bind (.input (.pair (.fst (.fst (.fst (.fst .arg)))) (.snd .arg)) edge) <|
  .value two (.pair (.snd (.fst (.fst .arg))) (.snd .arg))

theorem labels_run (a : Array ℕ) (i : ℕ) :
    val labels (a,i) = readPair a i := rfl

def smaller : T (Array ℕ × Edge) Edge :=
  .bind (.read .index (.fst .arg) (.fst (.snd .arg)) (number 0)) <|
  .bind (.read .index (.fst (.fst .arg)) (.snd (.snd (.fst .arg))) (number 0)) <|
  .branch (.idx .le (.snd (.fst .arg)) (.snd .arg))
    (.value ed (.snd (.fst (.fst .arg))))
    (.value ed (.pair (.snd (.snd (.fst (.fst .arg)))) (.fst (.snd (.fst (.fst .arg))))))

def project : T (Edge × ℕ) ℕ :=
  .branch (.idx .eq (.snd .arg) (.fst (.fst .arg)))
    (.value .index (.snd (.fst .arg))) (.value .index (.snd .arg))

def trial : T (Array ℕ × Pair) Pair :=
  .bind (.input (.pair (.fst .arg) (.fst (.snd .arg))) smaller) <|
  .bind (.input (.pair (.snd .arg) (.fst (.snd (.snd (.fst .arg))))) project) <|
  .bind (.input (.pair (.snd (.fst .arg)) (.snd (.snd (.snd (.fst (.fst .arg)))))) project) <|
  .value two (.pair (.snd (.fst (.fst .arg))) (.pair (.snd (.fst .arg)) (.snd .arg)))

def distinct : T Edge Bool :=
  .bind (.idx .eq (.fst .arg) (.snd .arg)) (.neg (.snd .arg))

def safe : T Pair Bool :=
  .bind (.input (.fst .arg) distinct) <|
  .bind (.input (.snd (.fst .arg)) distinct) <|
  .conj (.snd (.fst .arg)) (.snd .arg)

theorem val_branch {X Y : Type} (b : T X Bool) (p q : T X Y) (x : X) :
    val (.branch b p q) x =
      Cost.branch (val b x) (fun _ => val p x) (fun _ => val q x) :=
  erase_choose _ _ _

theorem smaller_run (a : Array ℕ) (e : Edge) :
    val smaller (a,e) = Greedy.choose a e := by
  simp only [smaller,val_bind,val_branch]
  rfl

theorem project_run (e : Edge) (v : ℕ) :
    val project (e,v) = Greedy.project e v := by
  rw [project,val_branch]
  rfl

theorem trial_run (a : Array ℕ) (p : Pair) :
    val trial (a,p) = Greedy.plan a p := by
  simp only [trial,val_bind,val_input,ReadView.run,smaller_run,project_run]
  rfl

theorem safe_run (p : Pair) : val safe p = Greedy.passes p := rfl

end GMP.Screen
