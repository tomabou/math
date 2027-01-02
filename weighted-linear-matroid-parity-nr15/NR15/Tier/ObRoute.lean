import NR15.Tier.OaTint
set_option autoImplicit false
noncomputable section
namespace NR53.Packing.Routes
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {n : ℕ} {U H : Type} {D : Skew.Family F (Fin n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin n}
open Recovery Recovery.Book
variable {b : Bool}
open Recovery.Groups Recovery.Pins
variable {g : Grid F} {v : Mem ℤ} {l : Mem Pointer} {t : ℕ} {u : Bool}
open Wedge Wedge.Recover Substitute Substitute.Pool Recovery.Labels
variable {p key id₀ : ℕ} {C : Mem Card} {a : Argument F} {w : Mem F}
variable {π σ : Fin n → ℤ} {γ : Fin n → Bool} {pin : Fin n}
open scoped Classical
variable {Z : Region} {d : H → Option Z.H}
variable [Fintype U] {G : R.Resolution} {k : H} {Q : H → Tagged F (Fin n) (Fin p)} 
  {A : Form F (Fin n → F)} {z : Fin n → F} {c e : ℤ}
variable [DecidableEq F] {B : Recovery.Book F} {W : Set ℕ} {s : ℕ} {ρ : Fin n → ℤ}
variable {T P : Tagged F (Fin n) (Fin p)} {M L J : Set (Fin n)} {V : Set ℕ}
  {y : Mem Selector} {B' : Recovery.Book F} {r : ℕ}

def Outlet (T : Tagged F (Fin n) (Fin p)) (pin : Fin n) (M J : Set (Fin n)) 
    (π σ : Fin n → ℤ) (Z : Region) (B : Recovery.Book F) (W : Set ℕ) (s : ℕ) :=
  ∀ (a : Argument F), initial a = Z.m → count a = p → branch a = true →
    (route a).1.2.1.2.1 = s → Set.EqOn B (route a).1.2.2 W → 
    ∀ c e, Query π σ pin M c e (atN n (route a).2) →
      (∀ i ∈ J, atN n (route a).2 i = 0) →
      Double.Serves a Z (responseTo T pin (route a).2)

theorem Outlet.keep (h : Outlet T pin M J π σ Z B W s) (e : Set.EqOn B B' W)
    (t : W ⊆ V) : Outlet T pin M J π σ Z B' V s :=
  fun a m u b v g => h a m u b v (e.trans (g.mono t))

structure Strand (T : Tagged F (Fin n) (Fin p)) (pin : Fin n) (M : Set (Fin n)) (π σ : Fin n → ℤ)
    (Z : Region) (B : Recovery.Book F) (W : Set ℕ) (y : Mem Selector) (r : ℕ) : Prop where
  top : ∀ i ∈ M, (y i.val).1 ≤ r
  path : ∀ i ∈ M, i ≠ pin → ∃ (P : Tagged F (Fin n) (Fin p)) (ρ : Fin n → ℤ)
    (L J : Set (Fin n)), 
    (∀ j, j ∈ L ↔ j ∈ M ∧ (y j.val).1 ≤ (y i.val).1) ∧ 
    (∀ j ∈ J, j ∈ M ∧ (y j.val).1 < (y i.val).1) ∧
    Realizes ρ σ (forget P) (stars F pin L) ∧ Extends pin P T ρ π L M ∧ 
    Outlet P pin L J ρ σ Z B W (y i.val).2

theorem Strand.start (h : Outlet T pin M ∅ π σ Z B W s)
    (t : Realizes π σ (forget T) (stars F pin M))
    (u : ∀ i ∈ M, y i.val = (0,s)) :
    Strand T pin M π σ Z B W y 0 := by
  refine ⟨fun i b => by rw [u i b],fun i b _ => ?_⟩
  rw [u i b]
  refine ⟨T,π,M,∅,fun j => ⟨fun w => ⟨w,?_⟩,And.left⟩,fun _ v => False.elim v,
    t,Extends.refl _ _ _ _,h⟩
  rw [u j w]

theorem Strand.keep (h : Strand T pin M π σ Z B W y r) (eq : Set.EqOn B B' W) 
    (s₀ : W ⊆ V) :
    Strand T pin M π σ Z B' V y r := by
  refine ⟨h.top,fun i b c => ?_⟩
  obtain ⟨A,k,X,H,j,t,u,x,v⟩ := h.path i b c
  exact ⟨A,k,X,H,j,t,u,x,v.keep eq s₀⟩

theorem Strand.advance (h : Strand P pin M ρ σ Z B W y r) (e : Extends pin P T ρ π M M) :
    Strand T pin M π σ Z B W y r := by
  refine ⟨h.top,fun i b c => ?_⟩
  obtain ⟨A,k,X,H,j,t,u,x,v⟩ := h.path i b c
  exact ⟨A,k,X,H,j,t,u,x.trans e,v⟩

/-! Route the query to its first affected saved layer, prove that protected entries vanish, and lift the resulting shot without changing its labels. -/
set_option maxHeartbeats 600000 in
theorem Strand.route_call (h : Strand T pin M π σ Z B W y r)
    (mass : initial a = Z.m) (names : count a = p) (on₀ : branch a = true)
    (steps : dispatch a = true) (width : Book.len a = n)
    (read : selector a = y) (eq : Set.EqOn B a.1.2.2 W)
    (q : Query π σ pin M c e (atN n a.2)) :
    Double.Serves a Z (responseTo T pin a.2) := by
  obtain ⟨i,t,w,m,u,f,b⟩ := first_layer steps width q
  obtain ⟨P,ρ,L,J,s,j,v,x,o⟩ := h.path i t w
  have k : prefixAxes a M i = L := by
    ext r
    rw [prefixAxes,read,s]
    rfl
  rw [k] at f b
  obtain ⟨c',g⟩ := x.query q u f b
  have ptr : (route a).1.2.1.2.1 = (y i.val).2 := by rw [m,read];rfl
  have book : Set.EqOn B (route a).1.2.2 W := by rw [m];exact eq
  apply (o a mass names on₀ ptr book c' e g ?_).mono (fun _ a₀ => x.shot v g b a₀)
  intro l l₀
  rw [m]
  change atN n (mask a (selector a i.val).1) l = 0
  rw [atN,Book.mask,tab_in _ _ (show l.val < Book.len a by rw [width]; exact l.isLt),
    read,ite_eq_right (j _ l₀).2.ne]

/-! Add one layer, reusing all earlier addresses. Only new axes receive the new depth and record pointer. -/
theorem Strand.splice {u : Mem Selector} (h : Strand P pin L ρ σ Z B W y r)
    (ext : Extends pin P T ρ π L M) (q : Realizes π σ (forget T) (stars F pin M))
    (t : Outlet T pin M L π σ Z B W s) 
    (same : ∀ i ∈ L, u i.val = y i.val)
    (next : ∀ i ∈ M, i ∉ L → u i.val = (r+1,s)) :
    Strand T pin M π σ Z B W u (r+1) := by
  have all (i : Fin n) (b : i ∈ M) : (u i.val).1 ≤ r+1 := by
    by_cases v : i ∈ L
    · rw [same i v]
      exact (h.top i v).trans (Nat.le_succ _)
    rw [next i b v]
  refine ⟨all,fun i b c => ?_⟩
  by_cases v : i ∈ L
  · obtain ⟨A,k,X,J,e,f,p,w,g⟩ := h.path i v c
    rw [same i v]
    refine ⟨A,k,X,J,fun j => ?_,fun j m => ?_,p,w.trans ext,g⟩
    · rw [e]
      by_cases l : j ∈ L
      · rw [same _ l]
        exact ⟨fun m => ⟨ext.sub l,m.2⟩,fun m => ⟨l,m.2⟩⟩
      refine ⟨fun m => (l m.1).elim,fun m => ?_⟩
      have z := m.2
      rw [next j m.1 l] at z
      exact (Nat.not_succ_le_self r (z.trans (h.top i v))).elim
    obtain ⟨l,a⟩ := f j m
    rw [same _ l]
    exact ⟨ext.sub l,a⟩
  rw [next i b v]
  refine ⟨T,π,M,L,fun j => ⟨fun m => ⟨m,all j m⟩,And.left⟩,fun j u => ?_,q,Extends.refl _ _ _ _,t⟩
  rw [same j u]
  exact ⟨ext.sub u,Nat.lt_succ_of_le (h.top j u)⟩

/-! Validation of long chains with column additions. If the test vanishes on the old part, only a row tip can enter that part. -/
theorem rows_access {x : Pointer} 
    (h : Double.Supplies P pin L ρ σ x (some Z) Z.m B)
    (r : Realizes ρ σ (forget P) (stars F pin L))
    (ext : Extends pin P T ρ π L M)
    (q : ∀ i ∈ M, σ i = 1 → i ∈ L) :
    Double.AtTip T pin M π σ x (some Z) Z.m B 1 := by
  intro v c t
  have s (i : Fin n) (e : i ∉ L) : atN n v i = 0 := by
    by_contra b
    obtain ⟨u,_,_,f⟩ := t.supported i b
    exact e (q i u f)
  obtain ⟨d,y⟩ := ext.query t t.nonzero s (fun _ _ => rfl)
  exact (h _ _ _ y).mono (fun _ a => ext.shot r y (fun _ _ => rfl) a)

theorem Strand.access (h : Strand T pin M π σ Z B W y r) (lim : n ≤ 4 * (Z.m+p+1))
    (data : B s = junction F n y) :
    ∀ B', Set.EqOn B B' (insert s W) →
      Double.Supplies T pin M π σ (true,s,1) (some Z) Z.m B' := by
  intro B' eq v c e q
  let a : Argument F := (((Z.m,p),(true,s,1),B'),v)
  have ptr : page a = junction F n y := (eq (Set.mem_insert _ _)).symm.trans data
  have k : dispatch a = true := by rw [dispatch,Book.root,ptr];rfl 
  have l : Book.len a = n := by
    rw [Book.len,Book.size,ptr]
    change (if n < 4 * (Z.m+p+1) then n else 4 * (Z.m+p+1)) = n
    split <;> omega
  have b : selector a = y := by rw [selector,ptr];rfl
  exact h.route_call rfl rfl rfl k l b (eq.mono (Set.subset_insert _ _)) q

end NR53.Packing.Routes

