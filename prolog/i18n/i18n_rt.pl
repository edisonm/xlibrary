:- module(i18n_rt,
          [ dictionary/1,
            i18n_entry_expander/4,
            language/1,
            '=~'/2,
            '~='/2,
            '=~~'/2
          ]).

:- use_module(library(i18n/i18n_op)).
:- use_module(library(i18n/i18n_support)).
:- use_module(library(clambda)).
:- init_expansors.

:- dynamic
    language/1,
    dictionary/1.

:- multifile
    language/1,
    dictionary/1. % for reverse translations, you can use more than one
                  % dictionary

:- meta_predicate
    '=~'(-,:),
    '~='(-,:),
    '=~~'(-,:).

%!  language(+Lang:language_t) is semidet.
%!  language(-Lang:language_t) is multi.
%
%   if not defined, assume the system language or English. Although is not
%   recommended, you can use several languages to look for translations.

language(Lang) :-
    ( %% Guess the system language using environment variables:
      variable_name(AppVariable),
      getenv(AppVariable, X),   % Read from application specific
                                % language variable
      atom_codes(X, [C1, C2|_]),
      atom_codes(Lang, [C1, C2])
    ->true
    ; Lang = en                 % take English by default
    ).

i18n_entry_expander((~), M, MsgId, MsgStr) :-
    i18n_entry(language, M, MsgId, MsgStr).
i18n_entry_expander((~~), M, MsgId, MsgStr) :-
    i18n_entry_dl(M, MsgId, MsgStr).

% Operator that Allows Run-Time language translation:

(Engl =~ M:Lang) :-
    i18n_process_term(i18n_entry(language), M, Lang, Engl).

% Run-Time language reverse translation:
(Engl ~= M:Dict) :-
    i18n_process_term(\ X^D^E^i18n_entry(dictionary, X, E, D), M, Dict, Engl).

(Term =~~ M:Term1) :-
    i18n_process_term(i18n_entry_dl, M, Term1, Term).

i18n_entry_dl(M, Dict, Lang) :-
    ( Dict = [S|_], nonvar(S) ->
      i18n_entry(dictionary, M, Engl, Dict),
      i18n_entry(language,   M, Engl, Lang)
    ; i18n_entry(language,   M, Engl, Lang),
      i18n_entry(dictionary, M, Engl, Dict)
    ).
