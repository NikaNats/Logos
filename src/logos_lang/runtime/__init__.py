"""The interpreter's semantics, in layers that each use only the ones before them.

``state``        what a running program holds: scopes, declared types, icons, resources
``enforcement``  declared types and the checks that keep them
``operators``    literals, arithmetic, comparison, logic, casts and text
``aggregates``   Processions, Diptychs, icons and module namespaces: build, read, amend
``calls``        mysteries, builtins, traditions' functions and native code

``LogosInterpreter`` (``logos_lang.interpreter``) joins them and adds statements, control
flow and the choice of engine. All three engines call the helpers defined here.
"""
