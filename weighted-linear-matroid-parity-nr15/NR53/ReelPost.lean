import NR53.ReelFind
import NR53.ReelScatter

/-! A partial direct-address table retaining the first successful proposal for each key. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

section
variable {W : Type} {b : V → ℕ} {g : V → Option W} {j : ℕ} {w : W}

def post (b : V → ℕ) (g : V → Option W) : List V → ℕ → Option W
  | [] => fun _ => none
  | v::l => match g v with
    | some t => store (post b g l) (b v) (some t)
    | none => post b g l

theorem posted (h : post b g u j = some w) :
    ∃ v ∈ u, b v = j ∧ g v = some w := by
  induction u with
  | nil => simp [post] at h
  | cons a l ih =>
    rw [post] at h
    cases q : g a with
    | none =>
      rw [q] at h
      obtain ⟨v,m,r⟩ := ih h
      exact ⟨v,List.mem_cons_of_mem _ m,r⟩
    | some z =>
      simp only [q] at h
      by_cases e : j = b a
      · rw [e,store_same] at h
        exact ⟨a,List.mem_cons_self,e.symm,q.trans h⟩
      · rw [store_other _ _ e] at h
        obtain ⟨v,m,r⟩ := ih h
        exact ⟨v,List.mem_cons_of_mem _ m,r⟩

theorem filled {v : V} (h : v ∈ u) (m : g v = some w) : ∃ z, post b g u (b v) = some z := by
  induction u with
  | nil => simp at h
  | cons a l ih =>
    by_cases e : v = a
    · subst a; exact ⟨w,by simp [post,m]⟩
    obtain ⟨z,r⟩ := ih ((List.mem_cons.mp h).resolve_left e)
    rw [post]
    cases q : g a with
    | none => exact ⟨_,r⟩
    | some t =>
      by_cases c : b v = b a
      · exact ⟨t,by simp [c]⟩
      · exact ⟨z,(store_other _ _ c).trans r⟩

def send (y : Y) (e : W → Y) (b : V → ℕ) (g : V → Option W) (l : List V) (i : ℕ) :=
  option y e (post b g l i)

theorem send_cons {y : Y} {e : W → Y} :
    send y e b g (p::u) =
      if (option y e (g p)).1 then store (send y e b g u) (b p) (option y e (g p))
      else send y e b g u := by
  funext i
  cases r : g p with
  | none => simp [send,post,r,option]
  | some t =>
    by_cases h : i = b p
    · simp [h,send,post,r,option]
    · simp [send,post,r,option,store_other _ _ h]

end

/-! A linear-time compiler for the first successful entry at each key. The code for the absent value is fixed even outside the domain. -/
section
variable {D : I → Type} {l : ∀ i, List (D i)} {f : ∀ i, D i → X}
    {a : I → Z} {r : ∀ i, List (D i) → Y} {d : I → X} {U : I → ℕ → ℝ}
variable {W : I → Type} {e' : ∀ i, W i → Y} {y : Y}

theorem paid_send {b : ∀ i, D i → ℕ} {g : ∀ i, D i → Option (W i)}
    {idx : Z × X → ℕ} {val : Z × X → Opt Y}
    (h : Budget T) (cap : ∀ i, ((l i).length:ℝ) ≤ T i)
    (data : Paid F a (fun i => image (d i) (f i) (l i)) T)
    (zero : Fixed F (fun _ : Z => y)) (key : Fixed F idx) (get : Fixed F val)
    (addr : ∀ i p, p ∈ l i → idx (a i,f i p) = b i p)
    (spec : ∀ i p, p ∈ l i → val (a i,f i p) = option y (e' i) (g i p)) :
    Paid F a (fun i => send y (e' i) (b i) (g i) (l i)) T := by
  apply linear (r := fun i => send y (e' i) (b i) (g i)) h cap data
    (((Fixed.bit false).pair zero).empty.paid _ h)
  let w := Fixed.var (F := F) (X := Z × X × Mem (Opt Y))
  let p := w.fst.pair w.snd.fst
  let u := p.seq get
  apply ((u.fst.branch (w.snd.snd.put (p.seq key) u) w.snd.snd).paid _
    (fun _ => le_rfl)).congr
  intro j
  rw [send_cons,addr _ _ (current_mem j),spec _ _ (current_mem j)]

end

end NR53.Reel
