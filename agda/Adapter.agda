{-# OPTIONS --safe --without-K #-}
module Adapter where

import Input as I
import PW as P
import Cook as C
open import Agda.Builtin.Bool using (Bool; true; false)

data Mode : Set where pw cook : Mode

both : Bool → Bool → Bool
both true b = b
both false b = false

termOK : Mode → I.Term → Bool
termOK m (I.lit _) = true
termOK m (I.var _) = true
termOK m (I.succT t) = termOK m t
termOK pw (I.half t) = false
termOK cook (I.half t) = termOK cook t
termOK m (I.dbl t) = termOK m t
termOK m (I.add t u) = both (termOK m t) (termOK m u)
termOK m (I.mul t u) = both (termOK m t) (termOK m u)

allowed : Mode → I.Form → Bool
allowed m I.bot = true
allowed m I.top = true
allowed pw (I.rel t) = termOK pw t
allowed cook (I.rel _) = false
allowed m (I.eq t u) = both (termOK m t) (termOK m u)
allowed m (I.lt t u) = both (termOK m t) (termOK m u)
allowed m (I.neg a) = allowed m a
allowed m (I.conj a b) = both (allowed m a) (allowed m b)
allowed m (I.disj a b) = both (allowed m a) (allowed m b)
allowed m (I.imp a b) = both (allowed m a) (allowed m b)
allowed pw (I.allB t a) = both (termOK pw t) (allowed pw a)
allowed pw (I.exB t a) = both (termOK pw t) (allowed pw a)
allowed pw (I.allLen _ _) = false
allowed pw (I.exLen _ _) = false
allowed cook (I.allB _ _) = false
allowed cook (I.exB _ _) = false
allowed cook (I.allLen t a) = both (termOK cook t) (allowed cook a)
allowed cook (I.exLen t a) = both (termOK cook t) (allowed cook a)

-- The entry points check 'allowed' before calling these total projections.
pwTerm : I.Term → P.Term
pwTerm (I.lit n) = P.lit n
pwTerm (I.var i) = P.var i
pwTerm (I.succT t) = P.add (P.lit 1) (pwTerm t)
pwTerm (I.half t) = P.lit 0
pwTerm (I.dbl t) = P.mul (P.lit 2) (pwTerm t)
pwTerm (I.add t u) = P.add (pwTerm t) (pwTerm u)
pwTerm (I.mul t u) = P.mul (pwTerm t) (pwTerm u)

cookTerm : I.Term → C.Term
cookTerm (I.lit n) = C.lit n
cookTerm (I.var i) = C.var i
cookTerm (I.succT t) = C.succ (cookTerm t)
cookTerm (I.half t) = C.half (cookTerm t)
cookTerm (I.dbl t) = C.dbl (cookTerm t)
cookTerm (I.add t u) = C.plus (cookTerm t) (cookTerm u)
cookTerm (I.mul t u) = C.times (cookTerm t) (cookTerm u)

pwFormula : I.Form → P.Formula
pwFormula I.bot = P.bot
pwFormula I.top = P.top
pwFormula (I.rel t) = P.rel (pwTerm t)
pwFormula (I.eq t u) = P.eq (pwTerm t) (pwTerm u)
pwFormula (I.lt t u) = P.lt (pwTerm t) (pwTerm u)
pwFormula (I.neg a) = P.neg (pwFormula a)
pwFormula (I.conj a b) = P.conj (pwFormula a) (pwFormula b)
pwFormula (I.disj a b) = P.disj (pwFormula a) (pwFormula b)
pwFormula (I.imp a b) = P.imp (pwFormula a) (pwFormula b)
pwFormula (I.allB t a) = P.allB (pwTerm t) (pwFormula a)
pwFormula (I.exB t a) = P.exB (pwTerm t) (pwFormula a)
pwFormula (I.allLen _ _) = P.bot
pwFormula (I.exLen _ _) = P.bot

cookFormula : I.Form → C.Formula
cookFormula I.bot = C.bot
cookFormula I.top = C.top
cookFormula (I.rel _) = C.bot
cookFormula (I.eq t u) = C.eq (cookTerm t) (cookTerm u)
cookFormula (I.lt t u) = C.lt (cookTerm t) (cookTerm u)
cookFormula (I.neg a) = C.neg (cookFormula a)
cookFormula (I.conj a b) = C.conj (cookFormula a) (cookFormula b)
cookFormula (I.disj a b) = C.disj (cookFormula a) (cookFormula b)
cookFormula (I.imp a b) = C.imp (cookFormula a) (cookFormula b)
cookFormula (I.allB _ _) = C.bot
cookFormula (I.exB _ _) = C.bot
cookFormula (I.allLen t a) = C.allLen (cookTerm t) (cookFormula a)
cookFormula (I.exLen t a) = C.exLen (cookTerm t) (cookFormula a)
