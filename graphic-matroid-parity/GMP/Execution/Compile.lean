import GMP.Execution.Procedure

/-!
# The cost function is the erasure of a uniform traced procedure

The witness is fixed before receiving an input. The equality covers both
projections on every input, including every branch of the procedure.
-/

namespace GMP.Execution

open GMP.Cost

variable {F X Y Z W : Type} [Field F] [DecidableEq F]

theorem compile {p : X → Run Y} (h : Checked F p) :
    ∃ c : Procedure F X Y, c.measured = p := by
  induction h with
  | value m => exact ⟨.value m,rfl⟩
  | observe h =>
    obtain ⟨e,rfl⟩ := term_compile h
    exact ⟨.observe e,rfl⟩
  | input m _ q =>
    obtain ⟨c,rfl⟩ := q
    exact ⟨.input m c,rfl⟩
  | output _ m p =>
    obtain ⟨c,rfl⟩ := p
    exact ⟨.output c m,rfl⟩
  | frame _ p =>
    obtain ⟨c,rfl⟩ := p
    exact ⟨.frame c,rfl⟩
  | branch b _ _ p q =>
    obtain ⟨e,rfl⟩ := term_compile b
    obtain ⟨c,rfl⟩ := p
    obtain ⟨d,rfl⟩ := q
    exact ⟨.branch e c d,funext fun x => erase_choose (e.eval x)
      (fun _ => c.eval x) (fun _ => d.eval x)⟩
  | bind b _ q =>
    obtain ⟨e,rfl⟩ := term_compile b
    obtain ⟨c,rfl⟩ := q
    exact ⟨.bind e c,funext fun x => erase_join (e.eval x) (fun y => c.eval (x,y))⟩
  | @invoke X W Y Z a _ _ s v _ _ p q =>
    obtain ⟨c,rfl⟩ := p
    obtain ⟨d,rfl⟩ := q
    exact ⟨.invoke s v c d,funext fun x => erase_join (c.eval (a x)) (fun y => d.eval (x,y))⟩
  | pipe _ _ p q =>
    obtain ⟨c,rfl⟩ := p
    obtain ⟨d,rfl⟩ := q
    exact ⟨.pipe c d,funext fun x => erase_join (c.eval x) d.eval⟩
  | @alloc X Y n d s hn hd =>
    exact ⟨.alloc s hn hd,funext fun x => fill_eq (d x) (n x)⟩
  | @extend X Y n d s hn hd =>
    refine ⟨.extend s hn hd,?_⟩
    funext x
    simp only [Procedure.measured,Procedure.eval,erase_post,fill_eq,Cost.extend]
  | write s i d => exact ⟨.store s .snd i d,rfl⟩
  | edit s i d => exact ⟨.update s .arg i d,rfl⟩
  | update s a i d => exact ⟨.update s a i d,rfl⟩
  | store s a i d => exact ⟨.store s a i d,rfl⟩
  | fresh => exact ⟨.reserve,funext Table.make_eq⟩
  | sparseWrite => exact ⟨.sparseWrite,funext Table.write_eq⟩
  | newArray s => exact ⟨.fresh s,funext fresh_eq⟩
  | appendCell s => exact ⟨.append s,funext append_eq⟩
  | exchangeCell s => exact ⟨.exchange s,funext exchange_eq⟩
  | @loop X n _ w _ p =>
    obtain ⟨c,rfl⟩ := p
    exact ⟨.loop w c,funext fun x => repeat_eq c.eval (n x) 0 x⟩
  | @repeatUntil X n _ w _ p =>
    obtain ⟨c,rfl⟩ := p
    exact ⟨.untilFlag w c,funext fun x => stop_eq c.eval (n x) 0 x⟩

theorem traces (p : Routine F X Y) :
    ∃ c : Procedure F X Y, ∀ x, erase (c.eval x) = p.run x := by
  obtain ⟨c,h⟩ := compile p.checked
  exact ⟨c,congrFun h⟩

end GMP.Execution
