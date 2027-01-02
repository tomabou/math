import NR15.Run.Tempo

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
variable {p : Motion S X} {r : Work S X} {K A ρ : ℝ}
  {l L w : List (Mem X)} {seat : Seat S X} {δ : ℝ}

variable {ok : S → Prop} {pad : Mem X}

variable {q : Tick S X Y} {pr : Print S X Y} {ds : List Y}

theorem Tempo.walk (h : Tempo q s buf u i ds t) (a : Mem X) (j : ℕ)
    (e : ∀ k, buf k = a (j+k)) (n : ℕ) (p : n+ds.length ≤ B) (d : Mem Y) :
    ∃ d' : Mem Y,
      Walk (advance q) ((B,a),s,j,n,d) ((B,a),u,j+i,n+ds.length,d') t ds.length ∧
      (∀ k < n, d' k = d k) ∧ Shows (fun k => d' (n+k)) ds := by
  induction h generalizing j n d with
  | nil =>
    rw [List.length_nil,add_zero,add_zero]
    exact ⟨d,.nil _,fun _ _ => rfl,.nil _⟩
  | @cons s a' u r c g y l t b z m _ ih =>
    have j₀ (k) : later r g k = a ((j+pull g)+k) := by
      unfold later; rw [e,add_assoc]
    obtain ⟨d',w,k,f⟩ := ih (j+pull g) j₀ (n+1) (by rw [List.length_cons] at p;omega)
      (store d n y)
    have a₀ : advance q ((B,a),s,j,n,d)
        ((B,a),a',j+pull g,n+1,store d n y) t := by
      refine ⟨decide_eq_true (by dsimp; rw [List.length_cons] at p;omega),m,(a',g,y),?_,rfl⟩
      simpa [consume,e] using z
    refine ⟨d',?_,fun i h => (k _ (by omega)).trans (store_other _ _ (by omega)),?_⟩
    · rw [List.length_cons,← add_assoc,show n+(l.length+1)=n+1+l.length by omega]
      exact .cons a₀ w
    rintro (_|i) o
    · simp [k n (by omega)]
    have z' := f i (by simpa using o)
    simp only [List.getElem_cons_succ,show n+i.succ=n+1+i by omega]
    exact z'

def settle (q : Tick S X Y) (pr : Print S X Y) : Work S X :=
  fun a b t => ∃ l : List Y, ∃ c, Tempo q a.1.2 a.2 b.1 b.2.1 l c ∧ l.length = a.1.1 ∧
    c+1 ≤ t ∧ ∀ d, Shows d l → pr (a.1,d) b.2.2 t

theorem pay_settle (h : Bill F q) (z : Bill F pr) (base : S → Y)
    (u : Fixed F base) : Bill F (settle q pr) := by
  apply Bill.uniform
  intro I a b T e
  choose l c m s v k using e
  have o : Budget T := fun i => le_trans
    (le_add_of_nonneg_left ((Nat.cast_nonneg _).trans (m i).length.2)) (v i)
  let d := fun i (_ : ℕ) => base (a i).1.2
  have w (i : I) : ∃ d' : Mem Y,
      Stopped (advance q) running ((((a i).1.1,(a i).2),(a i).1.2,0,0,d i),(a i).1.1)
        (((a i).1.1,(a i).2),(b i).1,(b i).2.1,(a i).1.1,d') (T i) ∧ Shows d' (l i) := by
    obtain ⟨d',r,_,t⟩ := (m i).walk (a i).2 0 (by simp) 0
      (B:=(a i).1.1) (by simp [s i]) (d i)
    simp only [zero_add,s i] at r t
    exact ⟨d',⟨_,_,r,le_rfl,by simp [running],v i⟩,t⟩
  choose y l₀ m₀ using w
  have n := Paid.input (F:=F) (a:=a) (T:=T)
  have j := (Fixed.num 0).paid (F:=F) a o
  have p := n.fst.snd.seq (u.empty.paid _ o)
  have r := (((n.fst.fst.pair n.snd).pair (n.fst.snd.pair (j.pair (j.pair p)))).pair
    n.fst.fst).seq ((clock_bill h).paid l₀)
  exact r.snd.fst.pair (r.snd.snd.fst.pair
    ((n.fst.pair r.snd.snd.snd.snd).seq (z.paid fun i => k i _ (m₀ i))))

end Flow

end NR15.Run
